#!/usr/bin/env python3
"""Generate the 2-panel publication chart for leanpcs-field-bench."""

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "assets", "leanpcs_field_wall.png")
os.makedirs(os.path.dirname(OUT), exist_ok=True)


def max_fold_bits_plain(log_q, n, r0=1):
    """Return (L0_max_fold_bits, worst_level_max_fold_bits) at theta=3 for leanVM plain WHIR."""
    folds, rates, cols = [6], [r0], [n - 6]
    rem, red = n - 6, 3
    while rem > 5:
        rates.append(rates[-1] + folds[-1] - red)
        k = min(4, rem)
        folds.append(k)
        cols.append(rem - k)
        rem -= k
        red = 1
    fbs = []
    for r, c in zip(rates, cols):
        bl = 2.0 ** (c + r)
        rho = (2.0 ** c - 1.0) / bl
        eta = math.sqrt(rho) / 3.0
        gamma = 1.0 - math.sqrt(rho) - eta
        L = 1.0 / (2.0 * eta * math.sqrt(rho))
        half = 3.5
        mca = (2.0 * half**5 + 3.0 * half * gamma * rho) / (3.0 * rho**1.5) * bl + half / math.sqrt(rho)
        fbs.append(log_q - math.log2(2.0 * L + mca))
    return fbs[0], min(fbs)


ns = list(range(18, 33, 2))
gf192_l0 = [max_fold_bits_plain(192.0, n)[0] for n in ns]
gf192_worst = [max_fold_bits_plain(192.0, n)[1] for n in ns]
gf256_worst = [max_fold_bits_plain(256.0, n)[1] for n in ns]

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.9,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.2, 5.2), dpi=220)
fig.patch.set_facecolor("#FFFFFF")

# --- Panel 1: Provable [BCHKS25] Fold Soundness Ceiling vs Polynomial Size n ---
ax1.set_facecolor("#FAFAFC")
ax1.axhspan(120, 160, color="#FDE8E8", alpha=0.55, zorder=0)
ax1.axhline(160, color="#B91C1C", linestyle="--", linewidth=1.6, zorder=2, label="160-bit target")
ax1.axhline(128, color="#6B7280", linestyle=":", linewidth=1.2, zorder=2, label="128-bit baseline")

ax1.plot(ns, gf256_worst, marker="s", linewidth=2.4, markersize=6.5, color="#0F766E",
         label="GF(2^256) worst level (theta=3 max)")
ax1.plot(ns, gf192_l0, marker="o", linewidth=2.1, markersize=6, color="#D97706",
         linestyle="-.", label="GF(2^192) Level 0 only (theta=3 max)")
ax1.plot(ns, gf192_worst, marker="D", linewidth=2.4, markersize=6.5, color="#DC2626",
         label="GF(2^192) worst level (theta=3 max)")

ax1.annotate("GF(2^192) fails\nfor all n >= 20\n(L3: 155.9b)",
             xy=(20, gf192_worst[1]), xytext=(18.5, 134.0),
             fontsize=8.3, fontweight="bold", color="#991B1B",
             arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.2),
             bbox=dict(boxstyle="round,pad=0.28", fc="#FFF5F5", ec="#DC2626", lw=0.8))

ax1.annotate("L0 itself fails\nfor n >= 28 (159.1b)",
             xy=(28, gf192_l0[5]), xytext=(26.2, 174.5),
             fontsize=8.3, fontweight="bold", color="#B45309",
             arrowprops=dict(arrowstyle="->", color="#B45309", lw=1.2),
             bbox=dict(boxstyle="round,pad=0.28", fc="#FFFBEB", ec="#D97706", lw=0.8))

ax1.annotate("n=32, L6: 133.4b\n(needs >=27b fold grind)",
             xy=(32, gf192_worst[-1]), xytext=(24.2, 121.5),
             fontsize=8.1, color="#991B1B",
             arrowprops=dict(arrowstyle="->", color="#991B1B", lw=1.1),
             bbox=dict(boxstyle="round,pad=0.25", fc="#FFF5F5", ec="#DC2626", lw=0.8))

ax1.annotate("GF(2^256) clears 160b\nthrough n=32 (197.4b)",
             xy=(32, gf256_worst[-1]), xytext=(18.5, 189.0),
             fontsize=8.3, fontweight="bold", color="#0F766E",
             arrowprops=dict(arrowstyle="->", color="#0F766E", lw=1.2),
             bbox=dict(boxstyle="round,pad=0.28", fc="#F0FDFA", ec="#0F766E", lw=0.8))

ax1.set_title("A. Provable [BCHKS25] Fold Soundness Ceiling (R = 1/2)", fontsize=11.5, fontweight="bold", pad=10)
ax1.set_xlabel("Multilinear Variables n  (2^n words; MAX_PCS_VARIABLES = 32)", fontsize=9.8)
ax1.set_ylabel("Max Achievable Fold Soundness (bits, no fold grind)", fontsize=9.8)
ax1.set_xticks(ns)
ax1.set_ylim(116, 250)
ax1.grid(True, linestyle="--", alpha=0.35)
ax1.legend(loc="upper right", fontsize=7.6, framealpha=0.95)

# --- Panel 2: 160-bit WHIR Proof Size & Verifier Merkle Keccak at n = 28, R = 1/2 ---
ax2.set_facecolor("#FAFAFC")
labels = [
    "GF(2^192)\n128b BCHKS\n(32B, base)",
    "GF(2^192)\n160b BCHKS\n(0 fold grind)",
    "GF(2^192)\n160b Unique\n(32B hash)",
    "GF(2^256)\n160b BCHKS\n(32B hash)",
    "GF(2^256)\n160b BCHKS\n(40B hash)",
]
proof_kb = [335.3, 0.0, 871.9, 445.0, 496.8]
keccak_k = [7.03, 0.0, 18.15, 8.97, 8.97]
colors = ["#64748B", "#DC2626", "#EA580C", "#0F766E", "#0284C7"]

x = np.arange(len(labels))
bars = ax2.bar(x, proof_kb, width=0.58, color=colors, edgecolor="#1F2937", linewidth=0.8, zorder=3)

for i, (bar, kb, kk) in enumerate(zip(bars, proof_kb, keccak_k)):
    if i == 1:
        ax2.text(bar.get_x() + bar.get_width() / 2, 120, "IMPOSSIBLE\n(fails L0-L5;\n>=20b fold\ngrind needed)",
                 ha="center", va="bottom", fontsize=8.4, fontweight="bold", color="#B91C1C",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#FFF5F5", ec="#DC2626", lw=1.0))
    else:
        ax2.text(bar.get_x() + bar.get_width() / 2, kb + 18,
                 f"{kb:.0f} KB\n({kk:.1f}k Keccak)",
                 ha="center", va="bottom", fontsize=8.4, fontweight="bold", color="#111827")

ax2.annotate("-49% smaller & -51% fewer\nKeccak vs GF(2^192) Unique",
             xy=(3.0, 560.0), xytext=(3.45, 775),
             fontsize=8.3, fontweight="bold", color="#0F766E", ha="center",
             arrowprops=dict(arrowstyle="->", color="#0F766E", lw=1.3),
             bbox=dict(boxstyle="round,pad=0.3", fc="#F0FDFA", ec="#0F766E", lw=0.9))

ax2.set_title("B. 160-Bit WHIR Proof Size & Verifier Hashing (n = 28, R = 1/2)", fontsize=11.5, fontweight="bold", pad=10)
ax2.set_ylabel("Expected Pruned Proof Size (KB, grind = 17)", fontsize=9.8)
ax2.set_xticks(x)
ax2.set_xticklabels(labels, fontsize=8.4)
ax2.set_ylim(0, 1020)
ax2.grid(True, axis="y", linestyle="--", alpha=0.35, zorder=0)

fig.suptitle("Why GF(2^192) Hits a 160-Bit Provable Soundness Wall in leanVM & leanPCS (MULFIELD)",
             fontsize=13.0, fontweight="bold", y=0.99)
fig.text(0.5, 0.01,
         "Exact [BCHKS25] Thm 4.6 model matching leanVM & leanPCS (#1179). Note: an unproved capacity conjecture reaches 220 KB on GF(2^192) at n=28.",
         ha="center", fontsize=8.2, color="#4B5563", style="italic")

plt.tight_layout(rect=[0, 0.035, 1, 0.94])
plt.savefig(OUT, dpi=220)
print(f"Saved chart to {OUT}")
