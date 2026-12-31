# Yang–Mills–Chern–Simons theory in three dimensions

Both manuscripts work at fixed, sufficiently large $\lvert k\rvert$. The first holds the Yang–Mills coupling fixed as the volume grows. The second keeps the three-torus fixed and compares two constructions of pure Chern–Simons theory.

|Reading order|Observable and geometry|Files|
|---|---|---|
|1. Mass gap at finite coupling|Local curvature bilinears in infinite volume and the transfer spectrum on spatial tori|[PDF](01_Mass_Gap/Mass_Gap.pdf) · [Source](01_Mass_Gap/Mass_Gap.tex)|
|2. Chern–Simons limit|Framed Wilson links on $\mathbb T^3$ and state spaces on closed surfaces|[PDF](02_Chern_Simons_Limit/Chern_Simons_Limit.pdf) · [Source](02_Chern_Simons_Limit/Chern_Simons_Limit.tex)|

## How the papers connect

The [first paper](01_Mass_Gap/Mass_Gap.tex) leaves open the identification of the low-energy band with a Chern–Simons state space. The [second paper](02_Chern_Simons_Limit/Chern_Simons_Limit.tex) extends its short-distance estimates to Wilson lines. These additional calculations determine the topological observables.

```mermaid
flowchart TD
    A["Lattice Yang–Mills–Chern–Simons"] -->|"Continuum limit at fixed coupling"| B["Periodic boxes"]
    B -->|"Growing volume, selected subsequences"| C["Local mass gap"]
    B -->|"Fixed three-torus, coupling to infinity"| D["Framed Wilson links"]
    E["Pure lattice Chern–Simons"] -->|"Continuum limit on the three-torus"| D
    D -->|"Sewing"| F["State spaces on closed surfaces"]
```

[All results](../README.md)
