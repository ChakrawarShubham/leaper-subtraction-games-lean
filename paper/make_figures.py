"""Figures for the paper. Every picture is computed from the game rule (mex recursion); nothing is drawn by hand.

Run from the repository root:  python paper/make_figures.py
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
from matplotlib.patches import Rectangle

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figs")
os.makedirs(OUT, exist_ok=True)

# value 0 is dark so that the losing positions stand out; the palette stays readable in greyscale
CMAP = ListedColormap(["#1b1b1b", "#f2f2f2", "#7fb2d9", "#e39a4f"])
NORM = BoundaryNorm([-0.5, 0.5, 1.5, 2.5, 3.5], 4)


def sg(moves, N, M=None):
    """Sprague-Grundy values G[x, y] on [0,N) x [0,M) by the mex recursion."""
    M = M or N
    G = np.zeros((N, M), dtype=np.int8)
    for x in range(N):
        for y in range(M):
            seen = set()
            for (u, v) in moves:
                if x >= u and y >= v:
                    seen.add(int(G[x - u, y - v]))
            g = 0
            while g in seen:
                g += 1
            G[x, y] = g
    return G


def show(ax, G, title, digits=False):
    N, M = G.shape
    ax.imshow(G.T, origin="lower", cmap=CMAP, norm=NORM, interpolation="nearest",
              extent=(-0.5, N - 0.5, -0.5, M - 0.5))
    ax.set_title(title, fontsize=9)
    ax.set_xlabel("$x$", fontsize=8)
    ax.set_ylabel("$y$", fontsize=8)
    ax.tick_params(labelsize=7)
    if digits:
        for x in range(N):
            for y in range(M):
                g = int(G[x, y])
                ax.text(x, y, str(g), ha="center", va="center", fontsize=4.6,
                        color="white" if g == 0 else "black")


def legend(fig):
    handles = [Rectangle((0, 0), 1, 1, facecolor=CMAP(i), edgecolor="0.4", linewidth=0.5) for i in range(4)]
    fig.legend(handles, ["value 0", "value 1", "value 2", "value 3"], loc="lower center", ncol=4,
               fontsize=8, frameon=False)


def fig_leaper():
    a, b, N = 2, 5, 44
    G = sg([(a, b), (b, a)], N)
    D0 = (b - a) * -(-b // a)
    fig, ax = plt.subplots(figsize=(3.6, 3.9))
    show(ax, G, f"two moves $({a},{b})$, $({b},{a})$")
    t = np.array([0, N])
    ax.plot(t, t + D0 - 0.5, color="#c0392b", lw=1.1)
    ax.plot(t + D0 - 0.5, t, color="#c0392b", lw=1.1)
    ax.set_xlim(-0.5, N - 0.5)
    ax.set_ylim(-0.5, N - 0.5)
    handles = [Rectangle((0, 0), 1, 1, facecolor=CMAP(i), edgecolor="0.4", linewidth=0.5) for i in range(3)]
    fig.legend(handles, ["value 0", "value 1", "value 2"], loc="lower center", ncol=3, fontsize=8, frameon=False)
    fig.tight_layout(rect=(0, 0.05, 1, 1))
    fig.savefig(os.path.join(OUT, "leaper.pdf"))
    plt.close(fig)
    return D0


def fig_three():
    N = 48
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.9))
    # left: b <= 2a
    a, b = 2, 3
    G = sg([(a, b), (b, a), (a + b, a + b)], N)
    show(axes[0], G, f"$T({a},{b})$, $b\\leq 2a$")
    p, r = 2 * a + b, a + 2 * b
    axes[0].annotate("", xy=(p, r), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.3))
    axes[0].annotate("", xy=(r, p), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.3))
    # right: linear regime m = 2
    a, b = 1, 3
    G = sg([(a, b), (b, a), (a + b, a + b)], N)
    show(axes[1], G, f"$T({a},{b})$, $b>2a$")
    p, r = 4 * a + b, 4 * b + a
    W = r - p
    axes[1].annotate("", xy=(p, r), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.3))
    axes[1].annotate("", xy=(r, p), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.3))
    t = np.array([0, N])
    axes[1].plot(t, t + W - 0.5, color="#c0392b", lw=1.0, ls="--")
    axes[1].plot(t + W - 0.5, t, color="#c0392b", lw=1.0, ls="--")
    for ax in axes:
        ax.set_xlim(-0.5, N - 0.5)
        ax.set_ylim(-0.5, N - 0.5)
    legend(fig)
    fig.tight_layout(rect=(0, 0.05, 1, 1))
    fig.savefig(os.path.join(OUT, "three.pdf"))
    plt.close(fig)


def fig_intro():
    """T(2,5), one of the two games pictured without analysis in Larsson-Saha-Yokoo: two windows that differ by the
    translation vector (22, 34) carry the same values."""
    a, b = 2, 5
    N, M = 78, 100
    G = sg([(a, b), (b, a), (a + b, a + b)], N, M)
    p, r = 22, 34
    for x in range(N - p):                      # the statement drawn is checked on the whole picture
        for y in range(x + 2, M - r):
            assert G[x + p, y + r] == G[x, y]
    fig, ax = plt.subplots(1, 1, figsize=(4.3, 5.4))
    show(ax, G, "$T(2,5)$")
    x0, y0, s = 4, 28, 22
    assert (G[x0:x0 + s, y0:y0 + s] == G[x0 + p:x0 + p + s, y0 + r:y0 + r + s]).all()
    for (u, v) in ((x0, y0), (x0 + p, y0 + r)):
        ax.add_patch(Rectangle((u - 0.5, v - 0.5), s, s, fill=False, edgecolor="#c0392b", linewidth=1.4))
    ax.annotate("", xy=(x0 + p - 0.5, y0 + r - 0.5), xytext=(x0 - 0.5, y0 - 0.5),
                arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.3))
    t = np.array([0, N])
    ax.plot(t, t, color="0.35", lw=0.8, ls=":")
    ax.set_xlim(-0.5, N - 0.5)
    ax.set_ylim(-0.5, M - 0.5)
    legend(fig)
    fig.tight_layout(rect=(0, 0.05, 1, 1))
    fig.savefig(os.path.join(OUT, "intro.pdf"))
    plt.close(fig)


def fig_shapes():
    games = [(5, 17), (7, 24), (5, 19)]
    fig, axes = plt.subplots(1, 3, figsize=(7.0, 2.9))
    for ax, (a, b) in zip(axes, games):
        N = 9 * (a + b)
        G = sg([(a, b), (b, a), (a + b, a + b)], N)
        show(ax, G, f"$T({a},{b})$, $b/a\\approx{b / a:.2f}$")
        ax.set_xticks([0, 3 * (a + b), 6 * (a + b)])
        ax.set_yticks([0, 3 * (a + b), 6 * (a + b)])
    legend(fig)
    fig.tight_layout(rect=(0, 0.07, 1, 1))
    fig.savefig(os.path.join(OUT, "shapes.pdf"))
    plt.close(fig)


if __name__ == "__main__":
    print("leaper band D0 =", fig_leaper())
    fig_three()
    fig_intro()
    fig_shapes()
    print("figures written to", OUT)
