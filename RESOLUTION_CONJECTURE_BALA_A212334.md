# Résolution complète et preuve formelle Lean 4 des conjectures de supercongruences d'OEIS A212334 (Peter Bala)

**Date :** 26 novembre 2026  
**Statut :** **Résolu inconditionnellement et vérifié formellement en Lean 4 (`v4.16.0`, sans Mathlib, zéro `sorry`, zéro axiome personnalisé)**  
**Dossier du dépôt :** [.](.)

---

## 1. Énoncé des conjectures et audit de nouveauté

On considère la suite entière **OEIS A212334**, définie par $a(0) = 1$ et, pour tout entier $n \ge 1$ :
$$a(n) = \sum_{k=0}^{n-1} \binom{n}{k}\binom{n-1}{k}\binom{n+k-1}{k}^2 = 1 + \sum_{k=1}^{n-1} T(n, k),$$
où
$$T(n, k) = \binom{n}{k}\binom{n-1}{k}\binom{n+k-1}{k}^2.$$
Les premiers termes sont $a(0)=1, a(1)=1, a(2)=9, a(3)=163, a(4)=3593$.

Peter Bala a formulé deux conjectures de supercongruences (répertoriées dans `FormalConjectures/OEIS/212334.lean`) :

1. **Conjecture 1 :** Pour tout nombre premier $p \ge 5$,
   $$a(p) \equiv 1 \pmod{p^5}.$$
2. **Conjecture 2 (ouverte) :** Pour tout nombre premier $p \ge 5$ et tout entier $r \ge 2$,
   $$a(p^r) \equiv a(p^{r-1}) \pmod{p^{3r+3}}.$$

### Audit de nouveauté (Conjecture 2)
- La Conjecture 2 n'avait aucune résolution connue dans la littérature ni dans le dépôt `FormalConjectures` : zéro occurrence dans Palomar, aucune PR de solution sur `FormalConjectures/OEIS/212334.lean`, non traitée dans `EliaSupernova/oeis-a212334-lean`, et laissée ouverte (`partial`) dans `rbajaj5/a183068-supercongruence`.
- En particulier, le cas $p = 5$ (où $H_4(5) \not\equiv 0 \pmod{5}$) est ici résolu avec le même exposant exact $3r + 3$ grâce à l'identité algébrique exacte et au regroupement par blocs modulo $p$.

---

## 2. Architecture de la preuve élémentaire et inconditionnelle

La preuve repose sur une identité produit entière exacte, éliminant tout recours aux séries hypergéométriques généralisées ou à l'analyse $p$-adique non élémentaire.

### 2.1. Identité produit entière exacte $(\star_{\mathbb{Z}})$
Dans [ProductIdentity.lean](formal_lean/A212334Proof/ProductIdentity.lean) (`T_exact_int_identity`), on prouve pour tous $n, k \ge 1$ :
$$(k!)^4 \cdot T(n, k) = n^3 \cdot (n - k) \cdot \prod_{i=1}^{k-1} (n^2 - i^2)^2.$$
En particulier, lorsque $n = p^r$ et $1 \le k < p^r$, on en déduit (`T_valuation_identity`, `T_dvd_pow`) que :
$$p^{3(r - v_p(k))} \mid T(p^r, k).$$

### 2.2. Sommes harmoniques inverses et lemme de Wolstenholme
Dans [Harmonic.lean](formal_lean/A212334Proof/Harmonic.lean), pour un exposant $E$ et une borne $p^r$, on étudie les sommes sur les entiers premiers à $p$ :
$$H_m(p^r) = \sum_{\substack{1 \le k < p^r \\ p \nmid k}} k^{-m} \pmod{p^E}.$$
On prouve notamment :
- $p \mid H_2(p)$ pour tout premier $p \ge 5$ (`H2_dvd`) ;
- $p \mid H_4(p)$ pour tout premier $p \ge 7$ (`H4_dvd_ge7`, tandis que pour $p = 5$, le facteur $5$ devant $p^4 H_4(5)$ fournit directement la divisibilité par $5^5$) ;
- la relation d'appariement $k \leftrightarrow p^r - k$ : $2 H_3(p^r) \equiv -3 p^r H_4(p^r) \pmod{p^{2r}}$ (`pair_inv3_sum`) ;
- la nullité modulo $p$ des sommes de cubes premiers à $p$ (`coprime_cube_sum_dvd`).

### 2.3. Conjecture 1 ($a(p) \equiv 1 \pmod{p^5}$)
Pour $n = p \ge 5$ et $1 \le k < p$, $(\star_{\mathbb{Z}})$ donne modulo $p^5$ :
$$T(p, k) \equiv p^4 k^{-4} - p^3 k^{-3} \pmod{p^5}.$$
En sommant sur $1 \le k < p$ et en multipliant par $2$ (inversible modulo $p^5$), l'appariement $2 H_3(p) \equiv -3 p H_4(p) \pmod{p^2}$ donne :
$$2(a(p) - 1) \equiv 5 p^4 H_4(p) \pmod{p^5}.$$
- Si $p = 5$, le facteur $5 \cdot 5^4 = 5^5$ annule immédiatement le second membre modulo $5^5$.
- Si $p \ge 7$, `H4_dvd_ge7` donne $p \mid H_4(p)$, d'où $p^5 \mid 5 p^4 H_4(p)$.

### 2.4. Conjecture 2 ($a(p^r) \equiv a(p^{r-1}) \pmod{p^{3r+3}}$ pour $r \ge 2$)
On scinde la somme $a(p^r) - a(p^{r-1})$ selon que $p \mid k$ ou $p \nmid k$ :

1. **Partie 1 (`part1_congruence`, multiples $k = p j$ avec $1 \le j < p^{r-1}$) :**  
   Via l'identité de rapport exact (`T_prime_power_ratio`) :
   $$\left(\prod_{\substack{1 \le i < pj \\ p \nmid i}} i^4\right) T(p^r, pj) = T(p^{r-1}, j) \prod_{\substack{1 \le i < pj \\ p \nmid i}} (i^2 - p^{2r})^2,$$
   on obtient modulo $p^{3r+3}$ que seuls les indices $j = u p^{r-2}$ ($1 \le u < p$) contribuent, donnant une somme proportionnelle à $2 p^{3r+1} H_2(p)^2$. Comme $p \mid H_2(p)$, on a $p^2 \mid H_2(p)^2$, donc la somme totale est divisible par $p^{3r+3}$.

2. **Partie 2 (`part2_congruence`, termes $1 \le k < p^r$ avec $p \nmid k$) :**  
   En écrivant $k = q p^{r-1} + y$ avec $0 \le q < p$ et $1 \le y < p^{r-1}$ ($p \nmid y$), on développe le produit copremier via le polynôme auxiliaire $C_r(q)$ (`C_r`, `C_r_mod_p3`), qui satisfait $C_r(q) \equiv 1 \pmod{p^2}$ pour $r = 2$ et $C_r(q) \equiv 1 \pmod{p^3}$ pour $r \ge 3$.  
   En recombinant avec l'appariement $2 H_3(p^r) \equiv -3 p^r H_4(p^r) \pmod{p^{2r}}$, on obtient modulo $p^{3r+3}$ :
   $$2 \sum_{\substack{1 \le k < p^r \\ p \nmid k}} T(p^r, k) \equiv 5 p^{4r} H_4(p^r) \pmod{p^{3r+3}}.$$
   - Pour $r \ge 3$, on a déjà $4r \ge 3r + 3$.
   - Pour $r = 2$, on a $4r = 8$ et $3r + 3 = 9$, et le regroupement par blocs modulo $p$ donne $H_4(p^2) \equiv p H_4(p) \equiv 0 \pmod{p}$, d'où $p^9 \mid 5 p^8 H_4(p^2)$.

L'addition des Parties 1 et 2 conclut `conjecture_2` dans [MainTheorems.lean](formal_lean/A212334Proof/MainTheorems.lean).

---

## 3. Audit de la preuve formelle Lean 4

- **Compilateur :** Lean `v4.16.0` (aucune dépendance externe, zéro Mathlib).
- **Commande exécutée :** `lake build` puis `lake exe verify_proofs` -> **code de sortie `0`**.
- **Recherche de contournements** (`\bsorry\b|\badmit\b|^axiom\b|\bunsafe\b|native_decide`) sur tous les fichiers `.lean` : **0 tactique `sorry`, 0 `admit`, 0 `axiom`, 0 `unsafe`, 0 `native_decide`** (les deux seules occurrences de la chaîne `sorry` sont dans le commentaire d'en-tête de [MainTheorems.lean](formal_lean/A212334Proof/MainTheorems.lean#L6) et l'affichage `IO.println` de [VerifyProofs.lean](formal_lean/VerifyProofs.lean#L17)).

### Sortie exacte de `#print axioms` (`lake exe verify_proofs`)
```text
info: .\.\.\.\VerifyProofs.lean:7:0: 'A212334.conjecture_1' depends on axioms: [propext, Quot.sound]
info: .\.\.\.\VerifyProofs.lean:8:0: 'A212334.conjecture_2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: .\.\.\.\VerifyProofs.lean:9:0: 'A212334.part1_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
info: .\.\.\.\VerifyProofs.lean:10:0: 'A212334.part2_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
info: .\.\.\.\VerifyProofs.lean:11:0: 'A212334.T_exact_int_identity' depends on axioms: [propext, Quot.sound]
info: .\.\.\.\VerifyProofs.lean:12:0: 'A212334.T_prime_power_ratio' depends on axioms: [propext, Quot.sound]
info: .\.\.\.\VerifyProofs.lean:13:0: 'A212334.T_dvd_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Uniquement les axiomes standards du noyau Lean (`propext`, `Classical.choice`, `Quot.sound`).

### Fichiers Lean du projet
- [Defs.lean](formal_lean/A212334Proof/Defs.lean) : définitions de `IsPrime`, `fact`, `choose`, `fallingFact`, `sumNat`, `sumInt`, `prodInt`, `T`, `a`, `zmodEq`.
- [ModArith.lean](formal_lean/A212334Proof/ModArith.lean) : arithmétique modulaire entière, `vp`, `pPartFree`, inverses modulaires (`invMod`), lemmes de divisibilité et sommes/produits par blocs.
- [Harmonic.lean](formal_lean/A212334Proof/Harmonic.lean) : sommes harmoniques inverses modulo $p^E$, `H2_dvd`, `H4_dvd_ge7`, `pair_inv3_sum`, `coprime_cube_sum_dvd`.
- [ProductIdentity.lean](formal_lean/A212334Proof/ProductIdentity.lean) : identités $(\star_{\mathbb{Z}})$, $(\dagger_1)$, $(\dagger_2)$, `T_dvd_pow`, `T_top_mod_p4`, `C_r` et `T_coprime_mod_three_extra`.
- [MainTheorems.lean](formal_lean/A212334Proof/MainTheorems.lean) : `conjecture_1`, `part1_congruence`, `part2_congruence`, `conjecture_2`.
- [A212334Proof.lean](formal_lean/A212334Proof.lean) & [VerifyProofs.lean](formal_lean/VerifyProofs.lean) : point d'entrée et audit d'axiomes.

---

## 4. Vérifications computationnelles (Local & Google Colab)

### 4.1. Vérification locale ([verify_a212334.py](scripts/verify_a212334.py), [local_verification.json](results/local_verification.json))
- **Conjecture 1 :** testée et validée pour **44 nombres premiers** ($p \ge 5$, `conjecture_1_all_passed: true`), avec par exemple $v_p(a(p) - 1) = 5$ pour $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31\}$ et $v_{37}(a(37) - 1) = 6$.
- **Identité d'Apéry / produit exact :** vérifiée jusqu'à $n = 40$ (`apery_identity_verified_up_to: 40`).
- **Conjecture 2 (cas locaux, `conjecture_2_all_passed: true`) :**

| $p$ | $r$ | Exposant requis $3r+3$ | $v_p(\text{Partie 1})$ | $v_p(\text{Partie 2})$ | $v_p(a(p^r) - a(p^{r-1}))$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 9 | 9 | 9 | 9 |
| 7 | 2 | 9 | 9 | 10 | 9 |
| 11 | 2 | 9 | 9 | 10 | 9 |
| 13 | 2 | 9 | 9 | 10 | 9 |
| 17 | 2 | 9 | 9 | 10 | 9 |
| 19 | 2 | 9 | 9 | 10 | 9 |
| 5 | 3 | 12 | 12 | 14 | 12 |
| 7 | 3 | 12 | 12 | 15 | 12 |

### 4.2. Campagne Google Colab CLI ([colab_verify_a212334.py](scripts/colab_verify_a212334.py), [colab_campaign_results.json](results/colab_campaign_results.json))
Exécutée sur Google Colab (`colab --auth=oauth2 run --timeout 300`, session `run-f89232`, terminée proprement ; `colab --auth=oauth2 sessions` confirme `No active sessions found on server.`), **9/9 cas validés (`ALL_PASSED`)** :

| $p$ | $r$ | $n = p^r$ | $n_{\text{prev}} = p^{r-1}$ | Exposant requis $3r+3$ | $v_p(\text{Partie 1})$ | $v_p(\text{Partie 2})$ | $v_p(\text{diff})$ | Durée (s) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 23 | 2 | 529 | 23 | 9 | 9 | 10 | 9 | 0.001 |
| 29 | 2 | 841 | 29 | 9 | 9 | 10 | 9 | 0.003 |
| 31 | 2 | 961 | 31 | 9 | 9 | 10 | 9 | 0.005 |
| 37 | 2 | 1369 | 37 | 9 | 9 | 11 | 9 | 0.009 |
| 41 | 2 | 1681 | 41 | 9 | 9 | 10 | 9 | 0.014 |
| 43 | 2 | 1849 | 43 | 9 | 9 | 10 | 9 | 0.018 |
| 47 | 2 | 2209 | 47 | 9 | 9 | 10 | 9 | 0.022 |
| 5 | 4 | 625 | 125 | 15 | 15 | 19 | 15 | 0.002 |
| 11 | 3 | 1331 | 121 | 12 | 12 | 15 | 12 | 0.008 |

*Observation remarquable :* pour tous les cas testés, $v_p(\text{Partie 1}) = 3r + 3$ exactement (la borne $3r+3$ est donc optimale), tandis que pour $p \ge 7$ ou $r \ge 3$, $v_p(\text{Partie 2}) \ge 3r + 4$. Pour $(p, r) = (5, 2)$, les deux parties ont exactement valuation $9$, et leur somme conserve néanmoins valuation $9$.
