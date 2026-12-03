# État de l'art : distances d'édition d'arbres

*Note du 3 décembre 2026.*

Cette note rassemble ce que la littérature établit sur la distance d'édition entre arbres :

- le problème de base et son calcul (sections 1 à 3) ;
- les variantes restreintes et enrichies (sections 4 et 5) ;
- les usages (section 6) ;
- les distances qui font intervenir un langage d'arbres ou un schéma (section 7) ;
- le cas de JSON (section 8).

La section 9 situe la distance sur les documents JSON formalisée dans `formal/`. La section 10 liste les questions ouvertes.

## Méthode et limites

Recherche documentaire du 3 décembre 2026, faite avec l'aide de Claude : quatre recherches menées en parallèle, puis un contrôle des énoncés repris ici.

Chaque résultat porte un **niveau de lecture** :

- **T** : texte complet ouvert, passage cité lu. La lecture s'est faite par recherche de mots-clés, pas de bout en bout.
- **R** : résumé seulement (page arXiv ou résumé de l'éditeur).
- **S** : énoncé repris d'une source secondaire lue en texte complet, nommée entre parenthèses.
- **E** : extrait de moteur de recherche ou métadonnées. À vérifier avant de citer.

Limites :

- Les pages de Springer, de l'ACM et d'Elsevier n'ont pas pu être ouvertes. Les articles fondateurs (Tai, Zhang et Shasha, Klein, Selkow, Zhang) sont cités à travers deux thèses lues en texte complet : Bille (2007) et Kuboyama (2007).
- Second contrôle effectué : onze pages arXiv ont été rouvertes, soit huit pour la section 2 (Bringmann et al. 2018, Mao, Dürr, Das et al. 2022 et 2025, Nogler et al., Kociumaka et Shahali, Hu et al.), puis JEDI, STED et Fisman et Meirom. Les définitions et théorèmes cités de JEDI, de Kuboyama, de Bille et de l'article JCSS 2013 ont été relus dans le texte.
- Aucune de ces lectures n'a encore été reprise par l'auteur du dépôt.
- « Rien trouvé » décrit ces recherches, pas la littérature.

## 1. Le problème de base

### 1.1 Arbres et opérations

Un arbre est enraciné et ses nœuds portent une étiquette. Il est *ordonné* si les enfants de chaque nœud sont rangés de gauche à droite, *non ordonné* sinon.

Tai (1979) définit trois opérations :

- **renommer** un nœud : changer son étiquette ;
- **supprimer** un nœud $v$ : ses enfants deviennent des enfants de son parent, à la place de $v$ ;
- **insérer** un nœud $v$ sous un nœud $w$ : $v$ adopte une suite consécutive d'enfants de $w$. Dans le cas non ordonné, $v$ adopte un sous-ensemble quelconque.

Chaque opération a un coût. La **distance d'édition** $\delta(T_1, T_2)$ est le coût minimal d'une suite d'opérations qui mène de $T_1$ à $T_2$. On parle de *coûts unitaires* quand chaque opération coûte 1, et de *coûts quelconques* (ou de cas pondéré) sinon.

### 1.2 Mappings

Un **mapping de Tai** entre $T_1$ et $T_2$ est un ensemble $M$ de paires de nœuds tel que, pour toutes paires $(s_1, t_1)$ et $(s_2, t_2)$ de $M$ :

1. $s_1 = s_2$ si et seulement si $t_1 = t_2$ ;
2. $s_1$ est un ancêtre de $s_2$ si et seulement si $t_1$ est un ancêtre de $t_2$ ;
3. $s_1$ est à gauche de $s_2$ si et seulement si $t_1$ est à gauche de $t_2$ (arbres ordonnés seulement).

(Kuboyama 2007, définition 2.46, **T**.)

Le coût d'un mapping est la somme de trois termes : les renommages des paires, la suppression des nœuds de $T_1$ absents de $M$, l'insertion des nœuds de $T_2$ absents de $M$.

**Théorème (Tai 1979).** La distance d'édition est le coût minimal d'un mapping de Tai. (**S**, Kuboyama 2007, théorème 2.50.)

Ce théorème relie la définition par suites d'opérations à une définition par appariement. Si le coût des opérations est une métrique, $\delta$ en est une (Kuboyama 2007, corollaire 2.51, **T**).

Toutes les variantes restreintes de la section 4 sont définies en restreignant la classe des mappings, et non la liste des opérations.

## 2. Arbres ordonnés

Notations : $n_i$ est la taille de $T_i$, $L_i$ son nombre de feuilles, $D_i$ sa profondeur, $d_i$ son degré maximal. On écrit $n$ quand les deux arbres ont la même taille. $\omega$ est l'exposant du produit de matrices.

### 2.1 Calcul exact

| Année | Auteurs | Résultat | Niveau |
|---|---|---|---|
| 1979 | Tai | Définition du problème. Algorithme en $O(n_1 n_2 L_1^2 L_2^2)$ | S (Bille 2007) |
| 1989 | Zhang, Shasha | $O(n_1 n_2 \min(L_1, D_1) \min(L_2, D_2))$ en temps, $O(n_1 n_2)$ en espace. $O(n^4)$ au pire | S (Bille 2007) |
| 1998 | Klein | $O(n_1^2 n_2 \log n_2)$ | S (Bille 2007) |
| 2001 | Chen | $O(n_1 n_2 + L_1^2 n_2 + L_1^{2{,}5} L_2)$ | S (Bille 2007) |
| 2007 | Demaine, Mozes, Rossman, Weimann | $O(n^3)$. Optimal parmi les algorithmes à stratégie de décomposition | T (version ICALP) |
| 2011 | Pawlik, Augsten (RTED) | $O(n^3)$ en temps, $O(n_1 n_2)$ en espace. Choisit la meilleure stratégie pour chaque entrée | R |
| 2016 | Pawlik, Augsten (APTED) | Même borne, mémoire réduite | E |
| 2021 | Mao | Coûts unitaires : $O(n^{2{,}9546})$, première borne sous-cubique | R |
| 2023 | Dürr | Coûts unitaires : $O(n^{2{,}9148})$ d'après Nogler et al. | R (le résumé de Dürr annonce une amélioration sans donner l'exposant) |
| 2025 | Nogler, Polak, Saha, Vassilevska Williams, Xu, Ye | Coûts quelconques : $n^3 / 2^{\Omega(\sqrt{\log n})}$. Coûts unitaires : $\tilde O(n^{(3+\omega)/2})$, soit $O(n^{2{,}6857})$ | R |

Bornes inférieures :

- **Coûts quelconques.** Un algorithme vraiment sous-cubique en donnerait un pour les plus courts chemins entre toutes les paires (APSP), dès que l'alphabet est de taille $\Omega(n)$. Sur un alphabet constant, il donnerait un algorithme en $O(n^{k-\varepsilon})$ pour la clique de poids maximal à $k$ sommets (Bringmann, Gawrychowski, Mozes, Weimann 2018, **R**). Nogler et al. (2025, **R**) montrent l'équivalence fine avec APSP.
- **Coûts unitaires.** La seule borne est héritée des mots : pas d'algorithme en $n^{2-\Omega(1)}$ sous l'hypothèse des vecteurs orthogonaux, même sur un alphabet d'une lettre (**T**, introduction de Kociumaka et Shahali 2025).

Bilan en 2026 : le cas pondéré est essentiellement cubique et lié à APSP. Le cas unitaire se situe entre $n^2$ et $n^{2{,}6857}$.

### 2.2 Distance bornée par $k$

On cherche la distance quand elle vaut au plus $k$.

| Année | Auteurs | Résultat | Niveau |
|---|---|---|---|
| 2005 | Touzet | $O(n k^3)$ | S (résumé d'Akmal et Jin) |
| 2021 | Akmal, Jin | $O(n k^2 \log n)$ | R |
| 2022 | Das, Gilbert, Hajiaghayi, Kociumaka, Saha, Saleh | $\tilde O(n + \mathrm{poly}(k))$ | R |
| 2023 | Das, Gilbert, Hajiaghayi, Kociumaka, Saha | Premier $O(n + \mathrm{poly}(k))$ pour des coûts quelconques. Bornes citées ensuite : $O(n + k^7 \log k)$ en coûts unitaires, $O(n + k^{15})$ en coûts quelconques | R ; bornes S (résumé de Kociumaka et Shahali) |
| 2025 | Kociumaka, Shahali | $O(n + k^6 \log k)$, coûts unitaires ou quelconques | R |

À titre de comparaison, la distance d'édition bornée entre mots se calcule en $O(n + k^2)$ (Myers ; Landau et Vishkin ; **S**, résumé de Das et al. 2022).

### 2.3 Approximation, temps sous-linéaire, mises à jour

| Année | Auteurs | Résultat | Niveau |
|---|---|---|---|
| 2019 | Boroujeni, Ghodsi, Hajiaghayi, Seddighin | Facteur $1+\varepsilon$ en $\tilde O(n^2)$. Facteur $O(\sqrt n)$ en temps quasi linéaire | E pour le premier ; S (résumé de Hu et al.) pour le second |
| 2022 | Seddighin, Seddighin | Facteur $3+\varepsilon$ en temps vraiment sous-quadratique | R |
| 2025 | Das, Gilbert, Hajiaghayi, Kociumaka, Saha | Premiers algorithmes dynamiques, par réduction à la distance d'édition de mots. Un rapport d'approximation passe de $n^{3/4}$ à $\tilde O(\sqrt n)$ ; le cadre exact de cette amélioration n'a pas été lu | R |
| 2026 | Hu, Kociumaka, Nogler, Saha | Facteur $n^{o(1)}$ en $O(n)$. Premier algorithme sous-linéaire. Algorithmes dynamiques, exact et à $1+\varepsilon$ près | R |

### 2.4 Problèmes voisins

- Distance d'édition à un langage algébrique et repliement d'ARN : premiers algorithmes vraiment sous-cubiques (Bringmann, Grandoni, Saha, Vassilevska Williams, **R**).
- Distance d'édition de Dyck bornée par $k$ : $O(n + k^{4{,}544184})$, randomisé (Fried et al. 2021, **R**). Facteur constant en $O(n^{1{,}971})$ (Das, Kociumaka, Saha 2021, **R**).

### 2.5 Synthèses

Bille (2005, **T** partiel), Akutsu (2010, **R**), Schwarz, Pawlik et Augsten (2017, **R**), Paaßen (2018, **R**). Aucune synthèse postérieure à 2020 trouvée.

## 3. Arbres non ordonnés

### 3.1 Difficulté

- La version de décision est **NP-complète**, même pour des arbres binaires sur un alphabet de deux lettres (Zhang, Statman, Shasha 1992 ; **S**, Kuboyama 2007, p. 31).
- Le problème est **MAX SNP-difficile**, donc sans schéma d'approximation polynomial sauf si P = NP (Zhang, Jiang 1994 ; **S**, Kuboyama 2007, p. 31). Kuboyama attribue déjà le cas binaire à cet article ; Kawaguchi et Hirata (2018, **T**) l'attribuent à Hirata, Yamamoto et Kuboyama (2011). Les deux attributions n'ont pas été départagées.
- L'alignement non ordonné est MAX SNP-difficile dès que l'un des arbres est de degré non borné, et polynomial à degré borné (Jiang, Wang, Zhang 1995 ; **S**, Kuboyama 2007, p. 46).

Aucun résultat de difficulté postérieur à 2018 trouvé pour le cas général.

### 3.2 Algorithmes exacts

| Année | Auteurs | Résultat | Niveau |
|---|---|---|---|
| 1994 | Shasha, Wang, Zhang, Shih | $O(4^{\ell_1+\ell_2} \min(\ell_1, \ell_2)\, n_1 n_2)$, où $\ell_i$ est le nombre de feuilles | S (Akutsu et al., arXiv 1712.05517) |
| 2011 | Akutsu, Fukagawa, Takasu, Tamura | Coûts unitaires : $O^*(2{,}62^k)$ pour une distance $k$ | S (même source) |
| 2014 | Akutsu, Tamura, Fukagawa, Takasu | $O(1{,}26^{n_1+n_2})$ | E |
| 2006, 2012 | Horesh, Mehr, Unger ; Higuchi et al. | Recherche A*, arbres non étiquetés puis étiquetés | S (Hong et al. 2017) |
| 2011 | Fukagawa et al. | Réduction à la clique maximum | R |
| 2017 | Hong, Kobayashi, Yamamoto | Programmation en nombres entiers, $O(n_1 n_2)$ sous-problèmes | T |
| 2021 | Paaßen | A* avec coûts quelconques | R |
| 2021 | Blažević, Canzar, Elbassioni, Matijević | Coupes pour la programmation en nombres entiers | R |

Cas polynomiaux : si $T_2$ est une suite (une seule feuille), le problème se résout en $O(n_1 n_2)$ ; il reste polynomial si $T_2$ a un nombre logarithmique de feuilles (**T**, Bille 2007, section 2.3.3).

## 4. Variantes restreintes : la hiérarchie des mappings

Pour retrouver un calcul polynomial sur les arbres non ordonnés, ou un calcul plus rapide sur les arbres ordonnés, la littérature restreint la classe des mappings. Une classe plus petite donne une distance plus grande.

On note $s_1 \vee s_2$ le plus petit ancêtre commun de $s_1$ et $s_2$.

### 4.1 Les classes

| Classe | Condition ajoutée à celle de Tai | Arbres ordonnés | Arbres non ordonnés |
|---|---|---|---|
| **Tai** | aucune | cubique (section 2) | NP-difficile (section 3) |
| **Alignement** (Jiang, Wang, Zhang 1995) | les deux arbres se plongent dans un même arbre où les nœuds appariés coïncident | $O(n_1 n_2 (d_1 + d_2)^2)$ | MAX SNP-difficile à degré non borné, polynomial à degré borné |
| **Contrainte** (Zhang 1995, 1996) | $s_3$ est sous $s_1 \vee s_2$ si et seulement si $t_3$ est sous $t_1 \vee t_2$ | $O(n_1 n_2)$ | $O(n_1 n_2\, d \log d)$, avec $d = d_1 + d_2$ |
| **Accordante** (Kuboyama 2007) | $s_1 \vee s_2 = s_1 \vee s_3$ si et seulement si $t_1 \vee t_2 = t_1 \vee t_3$ | non trouvé | $O(n^2 d)$ |
| **Préservant les ancêtres communs** | si $(s_1, t_1)$ et $(s_2, t_2)$ sont appariés, $(s_1 \vee s_2,\ t_1 \vee t_2)$ l'est aussi | non trouvé | $O(n^2 d)$ |
| **Descendante** (Selkow 1977) | si $(s, t)$ est apparié, leurs parents le sont aussi | $O(n_1 n_2)$ | $O(n^2 d)$ |
| **Ascendante** (Valiente 2001) | si $(s, t)$ est apparié, tous leurs descendants le sont | $O(n_1 + n_2)$ sans renommage | $O(n_1 + n_2)$ sans renommage |
| **Segmentale** (Kan, Higuchi, Hirata 2014) | si $(x, y)$ et $(x', y')$ sont appariés, $x'$ sous $x$ et $y'$ sous $y$, alors les parents de $x'$ et $y'$ sont appariés | quadratique | annoncé NP-difficile, non vérifié |

Sources : Kuboyama 2007 (définitions 2.65, 2.72, 2.75, 4.11 et 4.25, table 2.7, **T**) ; Kawaguchi et Hirata 2018 (théorème 3, **T**), où $d$ est le degré minimal ; Hong et al. 2017 (définition 4, **T**).

Pour la distance ascendante, l'algorithme linéaire de Valiente ne calcule qu'une distance sans renommage. Avec renommage, le calcul est MAX SNP-difficile (Yamamoto, Hirata, Kuboyama 2014, **R** ; le résumé ne précise pas si les arbres sont ordonnés).

La distance contrainte de Zhang se lit ainsi : des sous-arbres disjoints sont envoyés sur des sous-arbres disjoints (Bille 2005, **T**).

### 4.2 Équivalences et inclusions

Kuboyama (2007) met de l'ordre dans des définitions publiées séparément :

- contrainte = *structure-respecting* (Richter 1997) = *isolated-subtree* = semi-accordante (propositions 4.1 et 4.7, **T**) ;
- la distance « moins contrainte » de Lu, Su et Tang (2001), telle qu'imprimée, est équivalente à la distance contrainte. Kuboyama en donne une définition corrigée (définition 4.8), qui coïncide avec l'alignement (théorème 4.19, **T**). Selon Kuboyama, la condition explicite des mappings d'alignement n'avait pas été identifiée pendant dix ans ;
- la version corrigée, sur les arbres non ordonnés, n'admet pas d'approximation absolue polynomiale sauf si P = NP (**S**, Kuboyama 2007, p. 56).

Chaîne d'inclusions (Kuboyama 2007, figure 4.6, lue sur l'image de la page) :

$$\text{Tai} \supsetneq \text{alignement} \supsetneq \text{contrainte} \supsetneq \text{accordante} \supsetneq \text{Lu} \supsetneq \text{descendante}.$$

Pour les arbres non ordonnés, Kawaguchi et Hirata (2018, **T**) donnent : descendante $\subseteq$ préservant les ancêtres communs et la racine $\subseteq$ préservant les ancêtres communs $\subseteq$ accordante $\subseteq$ contrainte $\subseteq$ Tai. La classe ascendante est une sous-classe de Tai qui n'est pas incluse dans la classe contrainte (Kuboyama 2007, exemple 2.76).

Wang et Zhang (2001) donnaient déjà Tai $\supsetneq$ alignement $\supsetneq$ contrainte $\supsetneq$ descendante (**S**, Kuboyama 2007).

La distance contrainte serait la variante la plus générale qui reste calculable en temps polynomial sur les arbres non ordonnés (Yoshino, Hirata 2017, **E**).

Un problème voisin, l'**inclusion d'arbres**, demande si un arbre s'obtient à partir d'un autre par des suppressions seules. Il se résout en $O(n_1 n_2)$ pour les arbres ordonnés et il est NP-complet sans ordre (Kilpeläinen, Mannila 1995, **R**).

### 4.3 Propriétés de distance

| Distance | Métrique | Source |
|---|---|---|
| Tai | oui | Kuboyama 2007, corollaire 2.51, T |
| Alignement | **non** : la composée de deux mappings d'alignement n'en est pas toujours un | Kuboyama 2007, proposition 2.58 et corollaire 2.59, T |
| Contrainte | oui | Kuboyama 2007, corollaire 2.68, T |
| *Structure-preserving* (Tanaka, Tanaka 1988) | non : elle n'est pas symétrique | Kuboyama 2007, proposition 2.63, T |
| Accordante | oui, si le coût des opérations est une métrique | Kuboyama 2007, T |
| Segmentale | oui | Kan et al. 2014, R |
| Ascendante | oui pour la version sans renommage | Kuboyama 2007, table 4.1 |

### 4.4 Une remarque pour la suite

Toutes ces classes contraignent la **forme** des plus petits ancêtres communs : quelles paires ont le même, lequel est sous lequel. Aucune classe trouvée ne teste l'**étiquette** ou la **nature** du plus petit ancêtre commun.

## 5. Opérations plus riches

| Opérations | Référence | Résultat | Niveau |
|---|---|---|---|
| Insertion et suppression aux feuilles seulement | Selkow 1977 | $O(n_1 n_2)$. C'est la distance descendante | S (Bille 2005) |
| Opérations sur des sous-arbres entiers | Lu 1979 | Complexité non relevée | S (Bille 2005) |
| Insérer, supprimer, modifier, **déplacer** | Chawathe, Rajaraman, Garcia-Molina, Widom 1996 | $O(ne + e^2)$, où $n$ est le nombre de feuilles et $e$ une distance d'édition pondérée | T |
| Déplacer et **copier** un sous-arbre | Chawathe, Garcia-Molina 1997 | NP-difficile ; heuristique | T |
| Déplacement de sous-arbre | Garofalakis, Kumar 2005 | Plongement dans $L_1$ | T (définition) ; E (distorsion) |
| Déplacement de sous-arbre | Magniez, de Rougemont 2004 | NP-complet, annoncé pour la version longue | T |
| Trous à coût quelconque | Touzet 2003 | NP-difficile en général ; polynomial pour des trous qui sont des sous-arbres complets | S (Sridharamurthy et al.) |
| Réarrangement : topologie et permutation d'étiquettes | Bernardini, Bonizzoni, Della Vedova, Patterson 2019 | NP-difficile ; FPT ; facteur 4 si un arbre est binaire | R |
| Opérations sur les arcs (ARN) | Jiang, Lin, Ma, Zhang 2002 | Algorithmes exacts et approchés | R |
| Rétraction par déformation (arbres de fusion) | Wetzels, Garth 2022 ; Wetzels, Anders, Garth 2023 | Version contrainte : temps quartique, métrique. Version libre : NP-complète | R |

Le constat se répète : la distance de Tai est polynomiale sur les arbres ordonnés ; elle devient NP-difficile sans l'ordre, ou dès qu'on ajoute le déplacement ou la copie. Les outils de comparaison de code le disent ainsi : optimal sans déplacement en $O(n^3)$, NP-difficile avec (Falleri et al. 2014, transparents, **T**).

Regrouper, aplatir, emballer et déballer ne sont pas nommés comme opérations dans les sources lues. Ce sont des cas particuliers de l'insertion et de la suppression d'un nœud interne de Tai.

## 6. Outils, filtres et usages

**Outils de comparaison.** Ce sont des heuristiques sur des appariements, sans garantie d'optimalité.

- XML : LaDiff (Chawathe et al. 1996, **T**) ; XyDiff et X-Diff, ce dernier sur arbres non ordonnés avec mapping contraint (rapport de Cobéna, Abdessalem et Hinnach, **T**).
- Arbres de syntaxe : ChangeDistiller (Fluri et al. 2007, **T**) ; GumTree (Falleri et al. 2014, heuristique en $O(n^2)$ qui détecte les déplacements, **T** sur transparents).
- JSON Patch (RFC 6902, **T**) définit six opérations (`add`, `remove`, `replace`, `move`, `copy`, `test`) et aucune distance.

**Filtres.** Pour chercher les arbres proches d'un arbre donné, on écarte les candidats par une borne peu coûteuse, puis on calcule la distance exacte.

- Vecteurs de branches binaires : minorant de la distance, en temps linéaire (Yang, Kalnis, Tung 2005, **T**).
- *pq-grams* : minorant d'une distance pondérée par le degré (Augsten, Böhlen, Gamper 2010, **R**).
- Jointures de similarité (Tang, Cai, Mamoulis 2015, **T** ; Hütter, Pawlik, Löschinger, Augsten 2019, **R**) ; comparaison des minorants (Moravec, Bača 2026, **R**) ; calcul sur GPU (Fan, Lee, Zhang 2024, **T**).

**Usages.**

- Structures secondaires d'ARN (Shapiro, Zhang 1990, **R**).
- Traitement des langues : modèles d'édition d'arbres avec réordonnancement (Heilman, Smith 2010, **T**).
- Arbres de fusion en analyse topologique : Sridharamurthy et al. (2020, **T**) adoptent le mapping contraint pour rester polynomial ; d'autres classes restreintes suivent (Wetzels, Leitte, Garth 2022 ; Pont et al. ; **R**).
- Évaluation de modèles : reconnaissance de tableaux (TEDS, Zhong et al. 2019, **R**), similarité de code (Song et al. 2024, **R**), cohérence des sorties JSON de modèles de langue (STED, Wang et al. 2025, **R**).
- Apprentissage des coûts d'édition (Paaßen et al. 2018, **R**).

Dès que l'ordre des enfants n'a pas de sens, les applications choisissent une classe restreinte, le plus souvent la classe contrainte, pour garder un calcul polynomial.

## 7. Distances qui font intervenir un langage

Trois quantités se distinguent, pour un arbre $t$ et des langages $R$ et $T$ :

- **arbre à langage** : $\mathrm{dist}(t, T) = \min_{t' \in T} \delta(t, t')$ ;
- **langage à langage, au mieux** : $\min_{t \in R} \mathrm{dist}(t, T)$ ;
- **langage à langage, au pire** : $\mathrm{cost}(R, T) = \sup_{t \in R} \mathrm{dist}(t, T)$. C'est la distance de Hausdorff dirigée de $R$ vers $T$.

### 7.1 D'un document à un langage ou à un schéma

| Année | Auteurs | Modèle | Résultat | Niveau |
|---|---|---|---|---|
| 1972 | Aho, Peterson | Mot et grammaire algébrique | Analyse avec correction d'erreurs en $O(n^3)$ | S (résumé de Kociumaka et Saha) |
| 2004 | Boobna, de Rougemont | Document XML et DTD | Correcteur en temps linéaire | E |
| 2006 | Staworko, Chomicki | Document XML et DTD, réparations | Polynomial | E |
| 2007 | Suzuki | Document XML et DTD | Polynomial ; optimal sous des restrictions sur les opérations | T |
| 2007 | Suzuki | Les $k$ meilleurs scripts, grammaire d'arbres régulière | NP-difficile ; pseudo-polynomial pour les grammaires non ambiguës à un symbole | S (Amavi et al.) |
| 2014 | Amavi, Bouchou, Savary | Toutes les corrections à distance au plus un seuil | Complet ; exponentiel au pire | T |
| 2016 | Bourhis, Puppis, Riveros, Staworko | Arbre et langage régulier d'arbres | $\mathrm{dist}(t, T)$ se calcule efficacement | T (manuscrit des auteurs) |
| 2015 | Chatterjee, Henzinger, Ibsen-Jensen, Otop | Automate à pile et langage régulier | La distance à un automate à pile est indécidable | R |
| 2017 | Han, Ko | Arbre et automate d'arbres, distance d'alignement | $O(mn)$ à degré borné, $O(mn^2)$ sinon | E |

### 7.2 Entre deux langages, au mieux

- Ko, Han et Salomaa (2014, **T**) calculent $\min_{t_1 \in L,\, t_2 \in R} \delta(t_1, t_2)$ pour deux langages réguliers d'arbres et la distance **descendante** : $O(m^2 n^2)$ pour des automates de rang borné, $O(m^2 n^2 \log mn)$ pour les arbres d'arité quelconque.
- Pour la distance de Tai générale entre deux langages réguliers d'arbres, rien trouvé.
- Entre deux langages algébriques de mots, la distance n'est pas calculable (**S**, Ko et al. 2014, section 6).
- Langages à pile visible : distance relative décidable, EXPTIME-complète à seuil fixé (Cheon, Han, Ko, Salomaa 2019, **E**).

### 7.3 Entre deux langages, au pire : la réparation bornée

La question : tout élément de $R$ se transforme-t-il en un élément de $T$ en un nombre d'éditions borné indépendamment de l'élément ?

**Mots.** Benedikt, Puppis et Riveros (JCSS 2013, **T**) :

- si le coût est fini, il est au plus $(1 + |\mathrm{dag}(R)|) \cdot |T|$ (théorème 4.1) ;
- décider si le coût est fini est coNP-complet quand la cible est donnée par un automate déterministe (théorème 5.2), et PSPACE-complet quand les deux langages sont donnés par des automates non déterministes (corollaire 5.1) ;
- décider si $\mathrm{cost}(R, T) \le \theta$ est **PSPACE-complet**, y compris pour des automates déterministes (théorème 5.12). Calculer la valeur exacte est donc plus difficile que décider la finitude ;
- en flux, sans anticipation et à coût agrégé, la question du seuil est dans PTIME pour des automates déterministes, et une stratégie se calcule en temps polynomial (théorème 5.13).

Les mêmes auteurs calculent le nombre maximal d'éditions par caractère pour passer d'un langage régulier à un autre, et produisent l'éditeur en flux optimal en temps polynomial (ICALP 2011, **T**).

**Arbres.** Bourhis, Puppis, Riveros et Staworko (ICDT 2012 ; TODS 2016, **T** sur le manuscrit) :

- arbres ordonnés d'arité quelconque, opérations de Tai à coût unitaire, sans contrainte sur les arbres intermédiaires ;
- la finitude de $\mathrm{cost}(S, T)$ est caractérisée par une relation de couverture entre arbres de synopsis (théorème 5.7) ;
- complexité : coNEXPTIME-complet pour des automates d'arbres quelconques ; PSPACE-complet pour des DTD non récursives ; coNP-complet pour des DTD non récursives déterministes ;
- le manuscrit ne pose pas la question du seuil $\mathrm{cost}(S, T) \le \theta$, donc de la valeur exacte : le mot *threshold* n'y apparaît pas (recherche par mots-clés).

**Arbres en flux.** Bourhis, Puppis et Riveros (ICDT 2013 ; TOCS 2015, **T**) ramènent la réparation en flux à des jeux sur des systèmes à pile. Leur conclusion déclare inconnue la complexité exacte du calcul d'une stratégie optimale et de son coût, et demande si deux piles sont nécessaires.

**Prolongements.** Aucun pour les arbres. Fisman et Meirom (2026, **R**) définissent une distance de Hausdorff asymptotique entre langages de mots, pour la distance d'édition normalisée ; leur résumé ne mentionne pas les arbres.

### 7.4 Test de propriétés

- Magniez et de Rougemont (2004, **T**) : les langages réguliers d'arbres de rang borné sont testables pour la distance d'édition **avec déplacements**. Les auteurs écrivent que la testabilité pour la distance d'édition ordinaire est un problème ouvert bien connu.
- Fischer, Magniez et de Rougemont (2006, **T**, début seulement) : leurs résultats ne s'appliquent pas à la distance sans déplacement.
- Ndione, Lemay et Niehren (2015, **R**) : test de validité approchée par rapport à une DTD, sans déplacement, en temps dépendant de la profondeur et non de la taille.
- François, Magniez, de Rougemont et Serre (2016, **R**) : testeur en flux pour les langages à pile visible, en mémoire $\mathrm{poly}(\log n / \varepsilon)$.

### 7.5 Transducteurs

Tous les résultats trouvés portent sur des transducteurs de mots.

- Henzinger, Otop et Samanta (2014, **R**) : la robustesse lipschitzienne est indécidable, même pour des transducteurs déterministes.
- Aiswarya, Manuel et Sunny (2024, **R**) : distance entre deux transductions, définie comme le supremum sur les entrées de la distance entre les sorties ; la proximité est décidable pour les transducteurs fonctionnels.
- Filiot, Jecker, Madnani et Sunny (2025, **R**) : fonctionnalité et déterminisation approchées décidables ; uniformisation approchée indécidable.

Rien trouvé pour les transducteurs d'arbres, ni pour la synthèse d'une transformation d'arbres sous un objectif de distance.

## 8. JSON

### 8.1 JEDI

Hütter, Augsten, Kirsch, Carey et Li (SIGMOD 2022 ; version étendue lue, **T**) codent un document JSON par un arbre à quatre types de nœuds : objet, tableau, clé, littéral. Les enfants d'un tableau sont ordonnés, ceux d'un objet ne le sont pas.

La distance est définie par un mapping soumis à cinq contraintes (définition 1) :

1. injectivité ;
2. préservation des ancêtres ;
3. deux nœuds appariés ont le même type ;
4. l'ordre des enfants d'un tableau est préservé ;
5. « préservation des documents » : $\mathrm{lca}(v, v')$ est un ancêtre strict de $v''$ si et seulement si $\mathrm{lca}(w, w')$ est un ancêtre strict de $w''$.

La contrainte 5 est la condition du mapping contraint de Zhang (section 4.1). JEDI est donc la distance contrainte, avec un test de type et un mélange d'enfants ordonnés et non ordonnés.

- Calcul en $O(n_1 n_2 (d_1 + d_2) \log(d_1 + d_2))$, par un couplage biparti pour chaque paire de nœuds.
- **Théorème 1** : sans la contrainte 5, calculer la distance entre deux arbres JSON est NP-difficile. La preuve réduit la couverture exacte par des triplets.
- Le mot *metric* n'apparaît pas dans l'article.

### 8.2 Autres travaux

- Šopík et Strenáčik (2022, **R**) : une distance d'édition où les tableaux sont des multi-ensembles non ordonnés. Les rôles sont inversés par rapport à JEDI.
- JSON Schema : test d'inclusion entre schémas (Habib, Shinnar, Hirzel, Pradel 2021, **T**) ; génération de témoins, d'où satisfiabilité, inclusion et équivalence (Attouche et al. 2022, **R**) ; synthèse de programmes de conversion d'un schéma à un autre, sans distance (Stanek, Killough 2024, **R**).
- Bibliothèques de réparation de sorties de modèles de langue par rapport à un schéma : heuristiques, sans garantie de minimalité (**E**).

Rien trouvé sur une distance d'un document à un schéma JSON, sur une réparation minimale par rapport à un schéma JSON, ni sur une distance entre deux schémas JSON autre que l'inclusion.

## 9. Position de la distance JSON de ce dépôt

### 9.1 La distance

Une valeur JSON est un scalaire, un tableau (ordonné) ou un objet (non ordonné, à clés distinctes). Cinq opérations de coût 1, chacune avec son inverse :

| | Opération | Inverse |
|---|---|---|
| E1 | changer un scalaire en un autre | elle-même |
| E2 | ajouter une feuille (scalaire, `{}` ou `[]`) dans un objet ou un tableau | retirer une feuille |
| E3 | renommer une clé | elle-même |
| E4 | emballer une valeur : `v` devient `{k: v}` ou `[v]` | déballer |
| E5 | regrouper : placer un sous-ensemble de propriétés sous une nouvelle clé, ou un segment contigu d'un tableau dans un nouveau sous-tableau | aplatir |

$d(u, v)$ est le nombre minimal d'opérations pour passer de $u$ à $v$. Toute valeur intermédiaire est une valeur JSON. La définition précise est dans `notes/preuve-finitude.md`, section 1, et sa version formelle dans `formal/Finitude/Basic.lean` (`Op`, `Step`, `Steps`).

### 9.2 Par rapport à la littérature

- **Opérations.** E2 est l'insertion ou la suppression d'une feuille ; E4 et E5 sont l'insertion ou la suppression d'un nœud interne ; E1 et E3 sont des renommages. Ce sont les opérations de Tai, restreintes à celles qui laissent un document JSON valide. Sont exclues, par exemple, la suppression d'un objet à plusieurs propriétés placé dans un tableau, et la conversion d'un tableau en objet.
- **Définition.** $d$ est définie par suites d'opérations, alors que les classes de la section 4 et JEDI le sont par mappings. C'est une métrique par construction : chaque opération a un inverse de même coût.
- **Invariant.** Deux nœuds jamais retirés gardent un plus petit ancêtre commun de même **nature** (objet ou tableau) et, si c'est un tableau, le même ordre. Ce lemme est vérifié en Lean pour des positions marquées (`Steps.lca`, dans `formal/Finitude/Container.lean`). Aucune classe de la section 4 ne porte sur la nature de l'ancêtre commun (section 4.4).
- **Par rapport à JEDI.** JEDI impose la contrainte de Zhang ; regrouper et aplatir n'y sont pas disponibles à coût constant. À l'inverse, les contraintes de JEDI portent sur le type des nœuds appariés, pas sur celui de leur ancêtre commun.
- **Remarque, calculs à la main non vérifiés par programme.** Avec deux grands tableaux distincts `A` et `B`, JEDI donnerait 4 de `[A, B]` à `{"a": A, "b": B}`, alors que ce coût croît ici avec la taille de `A` et de `B`. JEDI donnerait encore 4 de là à `[B, A]`, mais un coût de l'ordre de la taille de `A` et `B` pour le passage direct de `[A, B]` à `[B, A]`, puisque l'ordre des tableaux doit être préservé. L'inégalité triangulaire serait alors en défaut. Ce n'est pas un résultat publié.

Ce qui n'est pas établi :

- une caractérisation de $d$ par mappings. La condition attendue est celle de Tai, plus la préservation de la nature et de l'ordre des ancêtres communs. Seul l'invariant ci-dessus, qui en est une condition nécessaire, est prouvé ;
- la complexité du calcul de $d(u, v)$. Le théorème 1 de JEDI rend la NP-difficulté plausible, mais sa preuve ne se transpose pas directement : sa variante est définie par mappings, et ses mappings autorisent des changements de nature que $d$ interdit.

### 9.3 Le problème au pire sur JSON Schema

Pour deux schémas $R$ et $T$, on pose $H(R, T) = \sup_{u \in R} \min_{v \in T} d(u, v)$. C'est la quantité $\mathrm{cost}(R, T)$ de la section 7.3, pour la distance $d$.

Sur un fragment sans récursion (types scalaires, objets fermés, tableaux bornés ou non, unions), `formal/` contient une preuve vérifiée par Lean d'un théorème de finitude. En paraphrase : pour deux schémas bien formés, $H(R, T)$ est fini si et seulement si chaque tableau non borné de premier niveau d'un document de $R$ peut être affecté à un emplacement dans un tableau non borné d'un document de $T$, avec inclusion des types d'éléments et préservation de la nature et de l'ordre des conteneurs communs. Un tableau est de premier niveau s'il n'est pas situé dans les éléments d'un autre tableau non borné. L'énoncé exact est `finitude` dans `formal/Finitude/Main.lean` ; `formal/README.md` décrit les définitions. La preuve papier est `notes/preuve-finitude.md`.

Réserves :

- les définitions et l'énoncé formel n'ont pas encore été relus par l'auteur du dépôt ;
- la paraphrase ci-dessus n'est pas l'énoncé formel : leur équivalence n'est pas formalisée, mais elle découle de la preuve papier et de la preuve Lean (`notes/preuve-finitude.md`, section 8.2) ;
- le théorème est un analogue de celui de TODS 2016, avec la même idée directrice. Il n'en est pas un corollaire par les codages naturels d'un document JSON en arbre ordonné : fusionner en un seul tableau de scalaires deux tableaux de scalaires portés par deux propriétés est borné dans leur modèle et infini ici ; regrouper deux propriétés non adjacentes coûte 1 ici et n'est pas borné dans le leur. Il n'y a pas de preuve qu'aucun autre codage ne convient.

### 9.4 Ce que l'état de l'art apporte à l'étape suivante

L'étape suivante vise la valeur exacte de $H$ et un adaptateur optimal. Trois points d'appui, à titre de pistes :

- **Distance d'un document à un schéma.** Les algorithmes de correction de la section 7.1 calculent $\min_{t' \in T} \delta(t, t')$ pour la distance de Tai ou l'une de ses restrictions. Ils sont le point de départ pour calculer $\min_{v \in T} d(u, v)$ ; leur adaptation à $d$ reste à faire.
- **Valeur exacte.** Pour les mots, le coût fini est borné par un polynôme et la question du seuil est PSPACE-complète (section 7.3). Pour les arbres, la valeur exacte n'est pas traitée dans TODS 2016. Un résultat sur la valeur exacte de $H$ ne serait donc pas une transposition directe.
- **Adaptateur optimal.** Pour les mots, une stratégie optimale se calcule en temps polynomial dans le cadre en flux sans anticipation. Pour les arbres en flux, la complexité de ce calcul est inconnue.

## 10. Questions ouvertes

Déclarées ouvertes par les auteurs lus :

- la testabilité des langages réguliers d'arbres pour la distance d'édition sans déplacement (Magniez, de Rougemont 2004) ; état en 2026 non vérifié ;
- la complexité exacte du calcul d'une stratégie optimale de réparation en flux sur les arbres, et de son coût ; la nécessité de deux piles (Bourhis, Puppis, Riveros, TOCS 2015).

Lacunes constatées dans ces recherches, sans déclaration des auteurs :

- l'écart entre $n^2$ et $n^{2{,}6857}$ pour la distance à coûts unitaires sur les arbres ordonnés, et entre $k^6$ et le $k^2$ des mots pour la distance bornée ;
- la distance de Tai générale entre deux langages réguliers d'arbres, au mieux ;
- la valeur exacte du coût au pire entre deux langages d'arbres ;
- toute distance d'un document à un schéma JSON, et toute distance au pire entre deux schémas JSON ;
- une classe de mappings définie par la nature des ancêtres communs.

## 11. Références

Le niveau de lecture figure à la fin de chaque entrée. Les auteurs sont désignés par leur nom seul. Un titre n'est donné que s'il a été lu sur une page ouverte ou dans la bibliographie d'une source lue.

### Fondements et synthèses

- Tai, *The tree-to-tree correction problem*, J. ACM 26:422–433, 1979. Non ouvert.
- Zhang, Shasha, *Simple fast algorithms for the editing distance between trees and related problems*, SIAM J. Comput. 18:1245–1262, 1989. Non ouvert.
- Klein, *Computing the edit-distance between unrooted ordered trees*, ESA 1998, LNCS 1461, p. 91–102. Non ouvert.
- Chen, *New algorithm for ordered tree-to-tree correction problem*, J. Algorithms 40:135–158, 2001. Non ouvert.
- Selkow, *The tree-to-tree editing problem*, Inform. Process. Lett. 6(6):184–186, 1977. Non ouvert.
- Bille, *A survey on tree edit distance and related problems*, Theoret. Comput. Sci. 337:217–239, 2005. http://www2.compute.dtu.dk/~phbi/files/publications/2005asotedarpJ.pdf (T, partiel)
- Bille, *Pattern Matching in Trees and Strings*, thèse, IT University of Copenhagen, 2007. https://arxiv.org/abs/0708.4288 (T, partiel)
- Kuboyama, *Matching and Learning in Trees*, thèse, Université de Tokyo, 2007. https://tk.cc.gakushuin.ac.jp/doc/kuboyama2007phd.pdf (T, partiel)
- Akutsu, synthèse, IEICE Trans. Inf. Syst. E93.D(2):208–218, 2010. https://www.jstage.jst.go.jp/article/transinf/E93.D/2/E93.D_2_208/_article (R)
- Schwarz, Pawlik, Augsten, SISAP 2017. https://link.springer.com/content/pdf/10.1007/978-3-319-68474-1_11.pdf (R)
- Paaßen, tutoriel sur l'algorithme de Zhang et Shasha, 2018. https://arxiv.org/abs/1805.06869 (R)

### Arbres ordonnés

- Demaine, Mozes, Rossman, Weimann, *An optimal decomposition algorithm for tree edit distance*, ICALP 2007 ; ACM Trans. Algorithms 6(1), 2009. https://erikdemaine.org/papers/TreeEdit_ICALP2007/paper.pdf (T, résumé et introduction)
- Pawlik, Augsten, RTED, PVLDB 5(4):334–345, 2011. https://arxiv.org/abs/1201.0230 (R)
- Pawlik, Augsten, APTED, Information Systems 56:157–173, 2016. (E)
- Bringmann, Gawrychowski, Mozes, Weimann, *Tree Edit Distance Cannot be Computed in Strongly Subcubic Time (unless APSP can)*, SODA 2018. https://arxiv.org/abs/1703.08940 (R)
- Mao, *Breaking the Cubic Barrier for (Unweighted) Tree Edit Distance*, FOCS 2021. https://arxiv.org/abs/2106.02026 (R)
- Dürr, *Improved Bounds for Rectangular Monotone Min-Plus Product and Applications*, 2023. https://arxiv.org/abs/2208.02862 (R)
- Nogler, Polak, Saha, Vassilevska Williams, Xu, Ye, *Faster Weighted and Unweighted Tree Edit Distance and APSP Equivalence*, 2025 ; STOC 2025 d'après un extrait (E). https://arxiv.org/abs/2411.06502 (R)
- Touzet, CPM 2005. (S, résumé d'Akmal et Jin)
- Akmal, Jin, ICALP 2021. https://arxiv.org/abs/2105.02428 (R)
- Das, Gilbert, Hajiaghayi, Kociumaka, Saha, Saleh, *$\tilde O(n + \mathrm{poly}(k))$-time Algorithm for Bounded Tree Edit Distance*, FOCS 2022. https://arxiv.org/abs/2209.07524 (R)
- Das, Gilbert, Hajiaghayi, Kociumaka, Saha, STOC 2023. https://arxiv.org/abs/2302.04229 (R)
- Kociumaka, Shahali, *Faster Algorithm for Bounded Tree Edit Distance in the Low-Distance Regime*, ESA 2025. https://arxiv.org/abs/2507.02701 (R ; T pour la borne inférieure, lue dans l'introduction)
- Boroujeni, Ghodsi, Hajiaghayi, Seddighin, STOC 2019, p. 709–720. https://dl.acm.org/doi/10.1145/3313276.3316388 (E)
- Seddighin, Seddighin, ITCS 2022, LIPIcs 215. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.115 (R)
- Das, Gilbert, Hajiaghayi, Kociumaka, Saha, *Dynamic Dyck and Tree Edit Distance: Decompositions and Reductions to String Edit Distance*, FOCS 2025. https://arxiv.org/abs/2510.17799 (R)
- Hu, Kociumaka, Nogler, Saha, *Tree Edit Distance: Near-Linear-Time Approximate, Sublinear, and Dynamic*, SODA 2027. https://arxiv.org/abs/2610.22250 (R)
- Bringmann, Grandoni, Saha, Vassilevska Williams, FOCS 2016 ; SIAM J. Comput. 48(2). https://arxiv.org/abs/1707.05095 (R)
- Fried, Golan, Kociumaka, Kopelowitz, Porat, Starikovskaya, 2021. https://arxiv.org/abs/2111.02336 (R)
- Das, Kociumaka, Saha, 2021. https://arxiv.org/abs/2112.05866 (R)

### Arbres non ordonnés

- Zhang, Statman, Shasha, *On the editing distance between unordered labeled trees*, Inform. Process. Lett. 42:133–139, 1992. Non ouvert.
- Zhang, Jiang, *Some MAX SNP-hard results concerning unordered labeled trees*, Inform. Process. Lett. 49:249–254, 1994. Non ouvert.
- Jiang, Wang, Zhang, *Alignment of trees – an alternative to tree edit*, Theoret. Comput. Sci. 143(1):137–148, 1995. Non ouvert.
- Shasha, Wang, Zhang, Shih, IEEE Trans. Syst. Man Cybern. 24(4):668–678, 1994. Non ouvert.
- Akutsu, Fukagawa, Takasu, Tamura, Theoret. Comput. Sci. 412:352–364, 2011. Non ouvert.
- Akutsu, Jansson, Li, Takasu, Tamura, *New and Improved Algorithms for Unordered Tree Inclusion*. https://arxiv.org/abs/1712.05517 (T, travaux antérieurs)
- Akutsu, Tamura, Fukagawa, Takasu, J. Discrete Algorithms 25:79–93, 2014. (E)
- Fukagawa, Tamura, Takasu, Tomita, Akutsu, BMC Bioinformatics 12(S1):S13, 2011. https://bmcbioinformatics.biomedcentral.com/articles/10.1186/1471-2105-12-S1-S13 (R)
- Hirata, Yamamoto, Kuboyama, CPM 2011, LNCS 6661, p. 402–415. (S, Kawaguchi et Hirata)
- Hong, Kobayashi, Yamamoto, *Improved Methods for Computing Distances between Unordered Trees Using Integer Programming*, 2017. https://arxiv.org/abs/1706.03473 (T)
- Paaßen, *An A\*-algorithm for the Unordered Tree Edit Distance with Custom Costs*, SISAP 2021. https://arxiv.org/abs/2108.00953 (R)
- Blažević, Canzar, Elbassioni, Matijević, *Anti Tai Mapping for Unordered Labeled Trees*, 2021. https://arxiv.org/abs/2107.08292 (R)

### Variantes restreintes

- Zhang, *Algorithms for the constrained editing distance between ordered labeled trees and related problems*, Pattern Recognition 28(3):463–474, 1995. Non ouvert.
- Zhang, *A constrained edit distance between unordered labeled trees*, Algorithmica 15:205–222, 1996. Non ouvert.
- Richter, *A new measure of the distance between ordered trees and its applications*, rapport 85166-CS, Université de Bonn, 1997. Non ouvert.
- Lu, Su, Tang, *A new measure of edit distance between labeled trees*, COCOON 2001, LNCS 2108, p. 338–348. Non ouvert.
- Valiente, *An efficient bottom-up distance between trees*, SPIRE 2001, p. 212–219. Non ouvert.
- Wang, Zhang, *Finding similar consensus between trees: an algorithm and a distance hierarchy*, Pattern Recognition 34:127–137, 2001. Non ouvert.
- Tanaka, Tanaka, *The tree-to-tree editing problem*, Int. J. Pattern Recognit. Artif. Intell. 2(2):221–240, 1988. Non ouvert.
- Kilpeläinen, Mannila, *Ordered and unordered tree inclusion*, SIAM J. Comput. 24(2):340–356, 1995. (R)
- Kan, Higuchi, Hirata, Fundamenta Informaticae 132:461–483, 2014. (R)
- Yamamoto, Hirata, Kuboyama, Int. J. Found. Comput. Sci. 25:307–329, 2014. (R)
- Yoshino, Hirata, Theory Comput. Syst. 60:759–783, 2017. (E)
- Kawaguchi, Hirata, *Earth Mover's Distances for Rooted Labeled Unordered Trees based on Tai Mapping Hierarchy*, ICPRAM 2018. https://www.scitepress.org/Papers/2018/66337/66337.pdf (T)

### Opérations plus riches, outils, filtres, usages

- Chawathe, Rajaraman, Garcia-Molina, Widom, SIGMOD 1996, p. 493–504. https://static.aminer.org/pdf/PDF/000/598/350/change_detection_in_hierarchically_structured_information.pdf (T)
- Chawathe, Garcia-Molina, SIGMOD 1997, p. 26–37. https://www.seas.upenn.edu/~zives/03s/cis650/P026.PDF (T)
- Garofalakis, Kumar, ACM Trans. Database Syst. 30(1):279–332, 2005. https://cseweb.ucsd.edu/classes/wi19/cse232B-a/papers/garofalakis.pdf (T)
- Touzet, Inform. Process. Lett. 85(3):123–129, 2003. (S)
- Bernardini, Bonizzoni, Della Vedova, Patterson, 2019. https://arxiv.org/abs/1904.01321 (R)
- Jiang, Lin, Ma, Zhang, J. Comput. Biol. 9(2):371–388, 2002. (R)
- Wetzels, Garth, 2022. https://arxiv.org/abs/2208.05850 (R)
- Wetzels, Anders, Garth, 2023. https://arxiv.org/abs/2308.08484 (R)
- Cobéna, Abdessalem, Hinnach, rapport Gemo 221, INRIA. http://abiteboul.com/gemoReports/GemoReport-221.pdf (T)
- Fluri, Würsch, Pinzger, Gall, IEEE Trans. Softw. Eng. 33(11):725–743, 2007. https://pinzger.github.io/papers/Fluri2007-changedistiller.pdf (T)
- Falleri, Morandat, Blanc, Martinez, Monperrus, ASE 2014, p. 313–324. https://www.labri.fr/perso/falleri/img/slides/ase14.pdf (T, transparents)
- Bryan, Nottingham (éd.), RFC 6902, *JSON Patch*, IETF, 2013. https://www.rfc-editor.org/rfc/rfc6902 (T)
- Yang, Kalnis, Tung, SIGMOD 2005, p. 754–765. https://www-cs.stanford.edu/people/kalnis/Publications/sigmod05.pdf (T)
- Augsten, Böhlen, Gamper, ACM Trans. Database Syst. 35(1), 2010. http://www.cosy.sbg.ac.at/~augsten/tods10/ (R)
- Tang, Cai, Mamoulis, PVLDB 8(11):1130–1141, 2015. https://www.vldb.org/pvldb/vol8/p1130-tang.pdf (T)
- Hütter, Pawlik, Löschinger, Augsten, ICDE 2019, p. 854–865. (R)
- Moravec, Bača, 2026. https://arxiv.org/abs/2609.03078 (R)
- Fan, Lee, Zhang, X-TED, PVLDB 17(7):1683–1696, 2024. https://www.vldb.org/pvldb/vol17/p1683-fan.pdf (T)
- Shapiro, Zhang, CABIOS, 1990, p. 309–318. (R)
- Heilman, Smith, NAACL 2010. https://aclanthology.org/N10-1145.pdf (T)
- Sridharamurthy, Masood, Kamakshidasan, Natarajan, IEEE Trans. Vis. Comput. Graph. 26(3):1518–1531, 2020. https://arxiv.org/abs/2207.08511 (T)
- Wetzels, Leitte, Garth, Comput. Graph. Forum 41(3):367–378, 2022. https://arxiv.org/abs/2204.02919 (R)
- Pont, Vidal, Delon, Tierny. https://arxiv.org/abs/2107.07789 (R)
- Paaßen, Gallicchio, Micheli, Hammer, ICML 2018, PMLR 80:3973–3982. https://arxiv.org/abs/1806.05009 (R)
- Zhong, ShafieiBavani, Jimeno Yepes, TEDS, 2019. https://arxiv.org/abs/1911.10683 (R)
- Song et al., ACL 2024. https://arxiv.org/abs/2404.08817 (R)
- Wang, Yu, Zhang, Jiang, Song, Deb, Liu, He, *STED and Consistency Scoring: A Framework for Evaluating LLM Structured Output Reliability*, 2025. https://arxiv.org/abs/2512.23712 (R)

### Langages, schémas, réparation bornée

- Aho, Peterson, SIAM J. Comput. 1(4):305–312, 1972. Non ouvert.
- Suzuki, *On Finding an Edit Script between an XML Document and a DTD*, Information and Media Technologies 2(1):178–190, 2007. https://www.jstage.jst.go.jp/article/imt/2/1/2_1_178/_pdf/-char/en (T)
- Staworko, Chomicki, EDBT Workshops 2006, LNCS 4254. (E)
- Boobna, de Rougemont, XSym 2004, LNCS 3186. (E)
- Amavi, Bouchou, Savary, *On Correcting XML Documents With Respect to a Schema*, The Computer Journal 57(5):639–674, 2014. https://perso.lisn.upsaclay.fr/savary/papers/ama-bou-sav-tcj-2013.pdf (T)
- Kociumaka, Saha, 2014. https://arxiv.org/abs/1411.7315 (R)
- Chatterjee, Henzinger, Ibsen-Jensen, Otop, 2015. https://arxiv.org/abs/1504.08259 (R)
- Han, Ko, CIAA 2017, LNCS 10329 ; Theoret. Comput. Sci. 787:127–137, 2019. (E)
- Ko, Han, Salomaa, *Top-Down Tree Edit-Distance of Regular Tree Languages*, LATA 2014, LNCS 8370, p. 466–477. https://toc.yonsei.ac.kr/~emmous/papers/lata14.pdf (T)
- Cheon, Han, Ko, Salomaa, DLT 2019, LNCS 11647, p. 127–139. (E)
- Benedikt, Puppis, Riveros, *Regular Repair of Specifications*, LICS 2011. (T)
- Benedikt, Puppis, Riveros, *The cost of traveling between languages*, ICALP 2011. https://users.dimi.uniud.it/~gabriele.puppis/articles/ICALP%202011b.pdf (T)
- Benedikt, Puppis, Riveros, *Bounded Repairability of Word Languages*, J. Comput. Syst. Sci. 79(8):1302–1321, 2013. (T)
- Puppis, Riveros, Staworko, ICDT 2012. https://www.cs.ox.ac.uk/people/cristian.riveros/papers/icdt12.pdf (T, résumé)
- Bourhis, Puppis, Riveros, Staworko, *Bounded Repairability for Regular Tree Languages*, ACM Trans. Database Syst. 41(3), 2016. https://criveros.ing.uc.cl/papers/tods16.pdf (T, manuscrit des auteurs)
- Bourhis, Puppis, Riveros, *Which DTDs are streaming bounded repairable?*, ICDT 2013 ; *Which XML schemas are streaming bounded repairable?*, Theory Comput. Syst. 57:1250–1321, 2015. (T)
- Fisman, Meirom, *Asymptotic Hausdorff and Language Similarity*, 2026. https://arxiv.org/abs/2605.09668 (R)
- Magniez, de Rougemont, *Property testing of regular tree languages*, ICALP 2004. https://www.irif.fr/~magniez/PAPIERS/mr-icalp04.pdf (T)
- Fischer, Magniez, de Rougemont, *Approximate Satisfiability and Equivalence*, LICS 2006. https://www.irif.fr/~magniez/PAPIERS/fmr-lics06.pdf (T, début)
- Ndione, Lemay, Niehren, *Sublinear DTD Validity*, LATA 2015. (R)
- François, Magniez, de Rougemont, Serre, ESA 2016, LIPIcs 57. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.43 (R)
- Henzinger, Otop, Samanta, FSTTCS 2014. https://arxiv.org/abs/1404.6452 (R)
- Aiswarya, Manuel, Sunny, *Edit Distance of Finite State Transducers*, ICALP 2024. https://devmanuel.github.io/papers/icalp24.pdf (R)
- Filiot, Jecker, Madnani, Sunny, 2025. https://arxiv.org/abs/2504.17299 (R)

### JSON

- Hütter, Augsten, Kirsch, Carey, Li, *JEDI: These aren't the JSON documents you're looking for...*, SIGMOD 2022 ; version étendue : https://arxiv.org/abs/2201.08099 (T)
- Šopík, Strenáčik, *Tree edit distance for hierarchical data compatible with HMIL paradigm*, 2022. https://arxiv.org/abs/2208.00782 (R)
- Habib, Shinnar, Hirzel, Pradel, *Finding Data Compatibility Bugs with JSON Subschema Checking*, ISSTA 2021. https://software-lab.org/publications/issta2021_JSON.pdf (T, résumé)
- Attouche, Baazizi, Colazzo, Ghelli, Sartiani, Scherzinger, PVLDB 15(13):4002–4014, 2022. https://arxiv.org/abs/2202.12849 (R)
- Stanek, Killough, 2024. https://arxiv.org/abs/2405.17681 (R)

### Signalés, non vérifiés

Ces éléments viennent d'extraits de moteur de recherche ou de la mémoire des outils. Ils ne doivent pas être cités sans contrôle.

- Akutsu et al. 2013 (Theoret. Comput. Sci. 470) : approximations à facteur constant pour une hauteur bornée, et une version restreinte W[1]-difficile.
- Hirata et al. 2011 : MAX SNP-difficulté dès la hauteur 2 ou le degré 2.
- Garofalakis et Kumar 2005 : distorsion $O(\log^2 n \log^* n)$ du plongement.
- Cormode et Muthukrishnan : distance d'édition de mots avec déplacements, approximation en $O(\log n \log^* n)$.
- Cobéna, Abiteboul, Marian (XyDiff, ICDE 2002) ; Wang, DeWitt, Cai (X-Diff, ICDE 2003) ; Nierman et Jagadish (WebDB 2002) ; Falleri et Martinez (ICSE 2024).
- Kailing et al. (EDBT 2004) ; Augsten et al. (TASM, ICDE 2010) ; Karpov et Zhang (PVLDB 2023).
- Blin et al. (arXiv 0812.3946) : liste d'auteurs et lieu de publication non confirmés.
- Svoboda et Mlýnková 2011 ; Thomo, Venkatesh, Ye (FoIKS 2008) ; Saha (FOCS 2014) ; Backurs et Onak (PODS 2016) ; Bourhis, Reutter, Suárez, Vrgoč (PODS 2017).
- Zhang, Wang, Shasha 1996 (distance de degré 2) : non placée dans la hiérarchie.
