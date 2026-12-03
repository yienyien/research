# Finitude de la distance entre deux schémas JSON non récursifs

*Note du 3 décembre 2026. Preuve rédigée avec Claude. Elle a été relue par un relecteur indépendant (un agent chargé de la réfuter), qui n'a trouvé ni erreur bloquante ni contre-exemple, puis confrontée à la preuve vérifiée par Lean du dossier `formal/` (section 8), ce qui a conduit aux corrections listées en section 8.5. Elle n'a pas encore été relue par Aurélien. La section 7 (décidabilité) a été ajoutée ensuite, le même jour, et relue par un second relecteur indépendant (un agent), qui n'a trouvé ni énoncé faux ni contre-exemple ; ses remarques sont intégrées. Elle n'est pas formalisée en Lean.*

## 0. Résultat

Pour deux schémas $R$ et $T$ du fragment $\mathcal{J}_1$ (unions comprises), la distance au pire $H(R, T)$ est finie si et seulement si chaque tableau non borné de premier niveau d'un document de $R$ peut être affecté à un emplacement d'un document de $T$, avec inclusion des types d'éléments et respect de la nature et de l'ordre des conteneurs communs (condition (C), section 4).

Quand c'est le cas, la preuve donne la borne

$$H(R, T) \;\le\; \max_{S} \big(|S|^\circ + |v_S| + 7k_S\big),$$

où le maximum porte sur les squelettes $S$ des documents de $R$, en nombre fini (section 4) : $|S|^\circ$ est le nombre de nœuds d'un document de squelette $S$ hors de ses tableaux de premier niveau, $k_S$ le nombre de ces tableaux, et $v_S$ le document de $T$ que la condition (C) associe à $S$.

Le résultat n'utilise pas l'hypothèse que les unions sont discriminées. Le théorème est vérifié par Lean ; la borne explicite ne l'est pas (section 8.3).

La finitude de $H$ est décidable dès que l'on sait calculer sur les types scalaires, et coNP-difficile (section 7).

## 1. Cadre

### 1.1 Valeurs

Une **valeur** JSON est un **scalaire** (`null`, un booléen, un nombre, une chaîne), un **tableau** $[v_1, \dots, v_n]$, suite ordonnée de valeurs, ou un **objet** $\{k_1 : v_1, \dots, k_n : v_n\}$, ensemble non ordonné de **propriétés** à clés distinctes ($n \ge 0$). Une **feuille** est un scalaire, `[]` ou `{}`. La **taille** $|v|$ est le nombre de valeurs imbriquées, $v$ comprise ; les clés ne comptent pas.

### 1.2 Opérations

Chaque opération s'applique à une sous-valeur, à n'importe quelle profondeur, coûte 1, et donne une valeur JSON.

| | Opération | Inverse |
|---|---|---|
| E1 | changer un scalaire en un autre | elle-même |
| E2 | ajouter une feuille : une propriété $k : f$ dans un objet sans clé $k$, ou un élément $f$ à une position d'un tableau | retirer une feuille |
| E3 | renommer une clé $k$ d'un objet en une clé $k'$ absente de cet objet | elle-même |
| E4 | emballer : $v$ devient $\{k : v\}$ ou $[v]$ | déballer |
| E5 | regrouper : $\{P \uplus Q\} \to \{P \uplus \{k : \{Q\}\}\}$ avec $k$ absente de $P$ ; $[\bar u, \bar v, \bar w] \to [\bar u, [\bar v], \bar w]$ | aplatir, permis pour un objet si les clés de $Q$ sont absentes de $P$ |

Ne sont pas des opérations : remplacer, déplacer ou copier un sous-arbre, réordonner un tableau.

### 1.3 Distance

$d(u, v)$ est le nombre minimal d'opérations qui mènent de $u$ à $v$. C'est une distance : chaque opération a un inverse de même coût, et les suites se concatènent.

### 1.4 Schémas

Le fragment $\mathcal{J}_1$ est engendré par

$$\tau \;::=\; s \;\mid\; \mathrm{obj}\{k_1 : \tau_1^{\,r_1}, \dots, k_n : \tau_n^{\,r_n}\} \;\mid\; \mathrm{arr}(\tau)[m, M] \;\mid\; \tau_1 \cup \tau_2$$

- $s$ est un type scalaire : un ensemble non vide de scalaires ;
- $\mathrm{obj}$ est un objet fermé, à clés distinctes ; $r_i$ vaut « requis » ou « optionnel » ;
- $\mathrm{arr}(\tau)[m, M]$ est un tableau de $m$ à $M$ éléments de type $\tau$, avec $0 \le m \le M \le \infty$ ; il est **non borné** si $M = \infty$ ;
- il n'y a pas de récursion.

$[\![\tau]\!]$ est l'ensemble des documents valides pour $\tau$. On pose

$$H(R, T) = \sup_{u \in [\![R]\!]} \; \min_{v \in [\![T]\!]} d(u, v).$$

### 1.5 Arbres et typage

Une valeur est vue comme un arbre : ses **nœuds** sont ses sous-valeurs ; un **conteneur** est un nœud objet ou tableau. Pour deux nœuds dont aucun n'est l'ancêtre de l'autre, on note $\mathrm{ppac}$ leur plus petit ancêtre commun ; c'est un conteneur, et chacun des deux nœuds se trouve dans une **branche** (un enfant) distincte de ce conteneur.

Une **suite** $s = (o_1, \dots, o_K)$ d'opérations mène de $u$ à $v$. Chaque opération crée au plus un nœud (ajouter une feuille, emballer, regrouper), ou en supprime au plus un (retirer une feuille, déballer, aplatir), ou ni l'un ni l'autre (changer un scalaire, renommer une clé). Un nœud de $u$ est **conservé** par $s$ s'il n'est supprimé par aucune opération ; c'est alors un nœud de $v$.

**Typage.** Si $v \in [\![t]\!]$, un *typage* de $v$ associe à chaque nœud le sous-type de $t$ qui le valide, une branche étant choisie à chaque union. Un tableau de $v$ est **non borné** (pour ce typage) si son type est $\mathrm{arr}(\theta)[m, \infty]$ ; $\theta$ est son **type d'éléments**. Un document typé de $R$ a des **tableaux de premier niveau** : ses tableaux non bornés qui ne sont pas situés dans un élément d'un autre tableau non borné. Ils sont deux à deux incomparables, et leur nombre est borné par une constante qui ne dépend que de $R$.

## 2. Lemmes sur les suites d'opérations

**Lemme 0 (ancêtres).** Soit $x$ et $y$ deux nœuds conservés par $s$. Alors $x$ est un ancêtre de $y$ dans $u$ si et seulement s'il l'est dans $v$.

*Preuve.* Une opération ajoute ou retire une feuille, ou bien insère ou supprime un conteneur en rattachant ses enfants à son parent, ou ne touche pas à la structure. Dans tous les cas la relation d'ancêtre entre les autres nœuds est inchangée. $\square$

**Lemme 1 (conteneur commun).** Soit $x$ et $y$ deux nœuds conservés par $s$, incomparables dans $u$. Alors ils sont incomparables dans $v$, leur ppac a la même nature (objet ou tableau) dans $u$ et dans $v$, et, si c'est un tableau, la branche de $x$ précède celle de $y$ dans $u$ si et seulement si c'est le cas dans $v$.

*Preuve.* L'incomparabilité vient du lemme 0. Pour le reste, il suffit de traiter une opération. E1 et E3 ne touchent pas à la structure. E2 n'ajoute ou ne retire qu'une feuille, sans changer l'ordre relatif des autres enfants. E4 insère ou supprime un conteneur à un seul enfant, qui n'est le ppac d'aucune paire de nœuds incomparables. E5 insère un objet sous un objet ou un tableau sous un tableau, ou fait l'inverse : si le ppac de $x$ et $y$ change, il passe d'un conteneur à un conteneur de même nature, et l'ordre des branches est conservé parce qu'un segment regroupé est contigu et qu'un tableau aplati est inséré à sa place. $\square$

Trois transformations ne sont donc pas des éditions bornées, pour des tableaux de scalaires :

- **fusionner** en un seul tableau de scalaires deux tableaux de scalaires portés par deux propriétés d'un objet. Soit $u = \{a : [x_1, \dots, x_n],\ b : [y_1, \dots, y_n]\}$. Une suite de moins de $n$ opérations conserve un $x_i$ et un $y_j$, puisque chaque opération supprime au plus un nœud. Leur ppac est un objet dans $u$, et le tableau racine dans un tableau de scalaires : le lemme 1 l'interdit. Il faut donc au moins $n$ opérations ;
- **convertir** un tableau de $n$ scalaires en un objet de $n$ scalaires : deux éléments conservés auraient un ppac de nature différente, d'où au moins $n - 1$ opérations ;
- **inverser** un tableau de $n$ scalaires distincts : deux éléments conservés et jamais changés garderaient leur valeur et leur ordre, d'où au moins $n - 1$ opérations.

L'hypothèse sur les scalaires compte. Si les éléments de la cible peuvent être des objets, $\{a : A,\ b : B\}$ devient $[\{c : A,\ d : B\}]$ en trois opérations : renommer $a$ et $b$, puis emballer dans un tableau.

Dans la suite de cette section, $X$ est un tableau de $u$ d'éléments $e_1, \dots, e_L$ (ses enfants, dans l'ordre).

**Définition.** L'élément $e_j$ est **intact** (pour $s$) s'il est conservé et si aucune opération de $s$ ne modifie son sous-arbre : aucun nœud n'y est créé, supprimé ou changé, aucune clé n'y est renommée. Emballer $e_j$, le placer dans un segment regroupé, ou supprimer l'un de ses ancêtres ne modifie pas son sous-arbre.

**Lemme 2 (éléments intacts).** Au plus $K$ éléments de $X$ ne sont pas intacts. Le sous-arbre d'un élément intact est le même dans $u$ et dans $v$.

*Preuve.* Une opération crée, supprime ou change au plus un nœud, ou renomme une clé d'un objet. Le sous-arbre d'un élément n'est modifié que si ce nœud ou cet objet s'y trouve, l'élément lui-même compris. Les sous-arbres des éléments de $X$ étant disjoints, une opération rend non intact au plus un élément. $\square$

On note $I$ l'ensemble des éléments intacts, ordonné comme dans $X$. Il est défini une fois pour toutes, pour la suite $s$ entière. Un élément de $I$ est conservé par tout préfixe de $s$ : le lemme 1 s'applique donc à chaque préfixe, c'est-à-dire « à tout instant ». Deux éléments de $I$ sont **voisins** s'ils sont consécutifs dans $I$ ; deux éléments intacts à des positions consécutives de $X$ sont en particulier voisins.

**Lemme 3 (séparations).** Le nombre de paires de voisins qui ont des parents différents dans $v$ est au plus $2K$. En particulier, au plus $2K$ indices $j$ sont tels que $e_j$ et $e_{j+1}$ sont intacts et ont des parents différents dans $v$.

*Preuve.* *(a) Intervalles.* À tout instant et pour tout nœud $y$, les éléments de $I$ situés sous $y$ forment un intervalle de $I$. Sinon il existe $a < b < c$ dans $I$ avec $a$ et $c$ sous $y$, et $b$ hors du sous-arbre de $y$. Le ppac de $a$ et $b$ est alors celui de $c$ et $b$ : c'est un ancêtre strict de $y$, et $a$ et $c$ y occupent la même branche. C'est un tableau d'après le lemme 1, puisque le ppac de $a$ et $b$ dans $u$ est $X$. Toujours par le lemme 1, cette branche précède celle de $b$ (car $a < b$) et la suit (car $b < c$) : contradiction.

*(b) Potentiel.* Soit $\Phi$ le nombre de paires de voisins qui ont des parents différents. Au départ $\Phi = 0$. On montre qu'une opération augmente $\Phi$ d'au plus 2.

- E1, E2, E3 ne changent le parent d'aucun nœud existant.
- Emballer un nœud $w$ ne change que le parent de $w$ ; si $w \in I$, au plus deux paires sont concernées. Déballer ne change que le parent de l'unique enfant, d'où au plus deux paires.
- Regrouper un segment d'un tableau $P$ sous un nouveau tableau $N$ : soit $J$ l'ensemble des éléments de $I$ situés sous $N$, enfants ou descendants ; c'est un intervalle d'après (a). Une paire dont les deux éléments changent de parent avait le parent $P$ et a le parent $N$. Considérons une paire dont un seul élément change de parent : cet élément, $e$, est un enfant de $P$ pris dans le segment, et l'autre, $e'$, ne l'est pas. Si $e'$ n'est pas un enfant de $P$, leurs parents différaient déjà et diffèrent encore, puisque $N$ est nouveau. Si $e'$ est un enfant de $P$ hors du segment, il n'est pas sous $N$ : la paire a un élément dans $J$ et l'autre dehors. Comme $e$ et $e'$ sont voisins, $e$ est une extrémité de l'intervalle $J$ ; il y a au plus deux telles paires.
- Regrouper ou aplatir dans un objet : à tout instant, un objet a au plus un enfant dans $I$, car deux éléments de $I$ ont pour ppac un tableau (lemme 1). L'élément déplacé avait un parent différent de celui de ses voisins, et c'est encore le cas.
- Aplatir un tableau $N$ dans un tableau $P$ : les enfants de $N$ prennent $P$ pour parent. Une paire dont un seul élément est concerné avait des parents différents ; $\Phi$ n'augmente pas. $\square$

**Corollaire 4 (longue plage).** Il existe un nœud $P$ de $v$ et au moins $\ell = \left\lceil \frac{L - 1 - 4K}{4K + 1} \right\rceil + 1$ positions consécutives de $X$ dont les éléments sont intacts et enfants de $P$ dans $v$. Si $\ell \ge 2$, $P$ est un tableau et ces éléments y apparaissent dans le même ordre que dans $X$.

*Preuve.* Parmi les $L - 1$ paires de positions consécutives, au plus $2K$ contiennent un élément non intact (lemme 2) et au plus $2K$ sont séparées (lemme 3). Les autres se répartissent en au plus $4K + 1$ plages de positions consécutives ; la plus longue convient. Deux éléments intacts enfants de $P$ ont $P$ pour ppac, qui est un tableau d'après le lemme 1, lequel donne aussi l'ordre. $\square$

## 3. Lemme de transport

**Lemme 5 (transport).** Soit $u$ et $v$ deux valeurs, $x_1, \dots, x_n$ des nœuds deux à deux incomparables de $u$, et $y_1, \dots, y_n$ des nœuds deux à deux incomparables de $v$, avec $n \ge 1$. On suppose que :

1. pour tout $i$, le sous-arbre de $x_i$ dans $u$ et celui de $y_i$ dans $v$ sont la même valeur ;
2. pour tous $i \ne j$, $\mathrm{ppac}_u(x_i, x_j)$ et $\mathrm{ppac}_v(y_i, y_j)$ ont la même nature, et, si ce sont des tableaux, la branche de $x_i$ précède celle de $x_j$ si et seulement si celle de $y_i$ précède celle de $y_j$.

Alors $d(u, v) \le |u|^\circ + |v|^\circ + 6n$, où $|u|^\circ$ est le nombre de nœuds de $u$ situés hors des sous-arbres des $x_i$, et de même pour $v$.

Le point important est que cette borne ne dépend pas de la taille des sous-arbres transportés.

*Preuve.* Si $n = 1$, il n'y a aucun ppac à comparer : on retire tout ce qui entoure $x_1$, puis on reconstruit ce qui entoure $y_1$. Le cas général suit le même plan. On ramène $u$ et $v$ à une même forme normale sans toucher aux sous-arbres marqués. Soit $w$ une valeur avec des nœuds marqués $z_1, \dots, z_n$ incomparables. Un nœud non marqué et hors des sous-arbres marqués est une **épine** s'il est l'ancêtre d'un nœud marqué, et un nœud **latéral** sinon.

- *Étape A.* On retire tous les nœuds latéraux, des feuilles vers la racine, par E2. Chaque sous-arbre latéral est suspendu à une épine, et chacun de ses nœuds devient une feuille une fois ses enfants retirés.
- *Étape B.* On supprime par déballage (E4) toute épine qui n'a qu'un enfant, racine comprise. Après cette étape, chaque épine a au moins deux enfants, qui sont des épines ou des nœuds marqués ; les épines sont exactement les ppac des paires de nœuds marqués.
- *Étape C.* On renomme (E3) chaque clé de chaque épine objet en une clé neuve, distincte de toutes les autres. Puis, tant qu'une épine a pour parent une épine de même nature, on l'aplatit dans son parent (E5). Les clés étant deux à deux distinctes, l'aplatissement d'un objet est toujours permis.

Le résultat $N(w)$ est un arbre dont les feuilles sont les sous-arbres marqués, dont les nœuds internes ont au moins deux enfants et alternent entre objet et tableau le long de chaque branche. Les étapes A, B et les aplatissements suppriment chacun un nœud non marqué distinct : au plus $|w|^\circ$ opérations. Après l'étape B, il y a au plus $n - 1$ épines, qui ont au plus $2n - 2$ enfants au total, donc l'étape C fait au plus $2n$ renommages. Ainsi $d(w, N(w)) \le |w|^\circ + 2n$.

*Unicité.* Les nœuds marqués sont conservés, donc d'après le lemme 1 la nature du ppac et l'ordre des branches de chaque paire sont les mêmes dans $w$ et dans $N(w)$. Or un arbre à nœuds internes alternés, ayant chacun au moins deux enfants, est déterminé par la nature du ppac de chaque paire de feuilles. En effet, soit $G$ le graphe sur les feuilles où deux feuilles sont reliées si leur ppac est un tableau. Si la racine est un tableau, $G$ est connexe ; si c'est un objet, $G$ ne l'est pas ; la nature de la racine est donc déterminée. Si la racine est un objet, chacun de ses enfants est une feuille ou un tableau, dont les feuilles forment une partie connexe de $G$ sans arête sortante : les enfants de la racine sont les composantes connexes de $G$. Si la racine est un tableau, le même raisonnement vaut pour le graphe complémentaire. On conclut par récurrence sur chaque enfant. L'ordre des enfants d'un nœud tableau est déterminé par l'ordre des branches d'une paire de feuilles prises dans deux enfants. C'est l'unicité de l'arbre canonique d'un cographe.

Par les hypothèses 1 et 2, $N(u)$ et $N(v)$ sont donc le même arbre aux clés des épines objets près. Au plus $2n$ renommages mènent de l'un à l'autre, les clés de $N(v)$ pouvant être choisies neuves. Comme chaque opération a un inverse de même coût, $d(N(v), v) = d(v, N(v))$, d'où

$$d(u, v) \le (|u|^\circ + 2n) + 2n + (|v|^\circ + 2n). \qquad \square$$

## 4. Énoncé

Soit $v$ un document typé de $T$. Un **emplacement** de $v$ est un couple $(P, i)$ où $P$ est un tableau non borné de $v$ à $c$ enfants et $0 \le i \le c$ : la position située juste avant le $(i+1)$-ième enfant, ou après le dernier. Son **type** est le type d'éléments de $P$. Étant donné des emplacements, on considère l'arbre obtenu en insérant une **feuille virtuelle** à chaque emplacement ; le ppac et l'ordre de deux emplacements distincts sont ceux de leurs feuilles virtuelles. Deux emplacements distincts d'un même tableau $P$ ont donc $P$ pour ppac.

**Condition (C).** Un document typé $u$ de $R$, de tableaux de premier niveau $X_1, \dots, X_k$ de types d'éléments $\rho_1, \dots, \rho_k$, *satisfait (C)* s'il existe un document typé $v$ de $T$ et des emplacements $\varepsilon_1, \dots, \varepsilon_k$ de $v$ tels que :

1. $[\![\rho_i]\!] \subseteq [\![\theta_i]\!]$, où $\theta_i$ est le type de $\varepsilon_i$ ;
2. si $\mathrm{ppac}_u(X_i, X_j)$ est un objet, alors $\varepsilon_i \ne \varepsilon_j$ et leur ppac est un objet ;
3. si $\mathrm{ppac}_u(X_i, X_j)$ est un tableau où $X_i$ précède $X_j$, alors $\varepsilon_i = \varepsilon_j$, ou bien leur ppac est un tableau où $\varepsilon_i$ précède $\varepsilon_j$.

La condition ne dépend de $u$ que par son **squelette typé** : $u$ privé du contenu de ses tableaux de premier niveau et de la valeur de ses scalaires, muni des branches d'union choisies par le typage et des types d'éléments $\rho_i$. Les squelettes typés des documents de $R$ sont en nombre fini : les tableaux bornés ont une longueur bornée, le contenu non borné est effacé, et il n'y a pas de récursion. Dans la suite, « squelette » désigne le squelette typé.

**Théorème.** Soit $R$ et $T$ dans $\mathcal{J}_1$. Alors $H(R, T) < \infty$ si et seulement si tout document typé de $R$ satisfait (C).

*Remarque 1.* La section 5 établit (C) pour tout typage de chaque document, et la section 6 n'utilise qu'un typage par document. Il revient donc au même de demander (C) pour un typage de chaque document de $R$.

*Remarque 2.* Un premier énoncé affectait chaque tableau $X_i$ à un tableau entier de $v$, et non à un emplacement. Il est faux dès qu'il y a des unions : pour $R = \mathrm{arr}(\mathrm{arr}(0) \cup \mathrm{arr}(1))[2, 2]$ et $T = \mathrm{arr}(0 \cup \mathrm{arr}(1))$, il prédit un coût infini, alors que $H = 2$. Un tableau cible peut porter à la fois des éléments transportés et un sous-tableau qui en porte d'autres, par exemple `[0, 0, 0, [1, 1, 1]]`.

## 5. Nécessité

Supposons $H(R, T) \le K$. Soit $u$ un document typé de $R$ et $X_1, \dots, X_k$ ses tableaux de premier niveau, de longueurs minimales $m_1, \dots, m_k$ dans $R$.

*Témoins.* Soit $\alpha_1, \dots, \alpha_q$ les occurrences de types de tableaux non bornés dans $T$, de types d'éléments $\theta_{\alpha_1}, \dots, \theta_{\alpha_q}$. Pour chaque $i$ et chaque $\alpha$ tel que $[\![\rho_i]\!] \not\subseteq [\![\theta_\alpha]\!]$, on choisit un témoin $w_{i,\alpha} \in [\![\rho_i]\!] \setminus [\![\theta_\alpha]\!]$. Soit $B_i$ la liste de ces témoins, ou un élément quelconque de $[\![\rho_i]\!]$ s'il n'y en a pas ; sa longueur est $r_i \le \max(q, 1)$.

*Document adverse.* Soit $u'$ le document obtenu en remplaçant le contenu de chaque $X_i$ par $B_i$ répété $N$ fois. On choisit $N$ assez grand pour que :

- $N r_i \ge m_i$ pour tout $i$ ; alors $u' \in [\![R]\!]$, avec le même squelette et le même typage hors des $X_i$ ;
- la quantité $\ell$ du corollaire 4, calculée avec $L = r_i N$, soit au moins $r_i$, au moins 2, et strictement plus grande que tout majorant fini de longueur de tableau figurant dans $T$.

*Extraction.* Soit $v \in [\![T]\!]$ et $s$ une suite de longueur au plus $K$ de $u'$ à $v$ ; on fixe un typage de $v$. Pour chaque $i$, le corollaire 4 donne un tableau $P_i$ de $v$ et une plage d'au moins $\ell$ positions consécutives de $X_i$ dont les éléments sont intacts et enfants de $P_i$. Comme $P_i$ a plus d'enfants que tout majorant fini de $T$, il est non borné ; soit $\alpha$ l'occurrence qui le type. Tous ses enfants sont dans $[\![\theta_\alpha]\!]$. La plage contient $r_i$ positions consécutives, donc tous les éléments de $B_i$, inchangés (lemme 2). Si $[\![\rho_i]\!] \not\subseteq [\![\theta_\alpha]\!]$, le témoin $w_{i,\alpha}$ serait dans $[\![\theta_\alpha]\!]$ : contradiction. Donc $[\![\rho_i]\!] \subseteq [\![\theta_\alpha]\!]$.

Soit $f_i$ le premier élément de la plage et $\varepsilon_i$ l'emplacement de $P_i$ situé juste avant $f_i$. La condition 1 est établie.

*Conditions 2 et 3.* Soit $i \ne j$. Les éléments $f_i$ et $f_j$ sont conservés et incomparables dans $u'$, où leur ppac est $\mathrm{ppac}(X_i, X_j)$. Le lemme 1 s'applique.

- Si $P_i = P_j$ : le ppac de $f_i$ et $f_j$ dans $v$ est ce tableau. Donc $\mathrm{ppac}(X_i, X_j)$ est un tableau, et $f_i$ précède $f_j$ si $X_i$ précède $X_j$. Les emplacements sont distincts, dans le même tableau et dans le bon ordre.
- Si $P_i$ et $P_j$ sont incomparables : le ppac des emplacements est celui de $f_i$ et $f_j$, avec les mêmes branches. Sa nature et l'ordre sont ceux de $\mathrm{ppac}(X_i, X_j)$.
- Si $P_i$ est un ancêtre strict de $P_j$ : soit $c$ l'enfant de $P_i$ qui contient $P_j$ ; ce n'est pas $f_i$, puisque $f_i$ et $f_j$ sont incomparables. Le ppac de $f_i$ et $f_j$ est $P_i$, un tableau ; donc $\mathrm{ppac}(X_i, X_j)$ est un tableau, et $f_i$ est avant $c$ si et seulement si $X_i$ précède $X_j$. L'emplacement $\varepsilon_i$, situé juste avant $f_i$, est du même côté de $c$ que $f_i$. Le cas symétrique est identique.

Dans les trois cas les conditions 2 et 3 sont satisfaites. Elles ne portent que sur le squelette, commun à $u$ et $u'$ : $u$ satisfait (C). $\square$

## 6. Suffisance

Supposons que tout document typé de $R$ satisfait (C). Pour chaque squelette, on fixe un document typé $v$ de $T$ et des emplacements $\varepsilon_1, \dots, \varepsilon_k$ donnés par (C).

Soit $u$ un document de ce squelette, et $A_i$ la valeur (un tableau) de $X_i$. Si $k = 0$, le document est de taille bornée et $d(u, v) \le |u| + |v|$ suffit. On suppose donc $k \ge 1$.

*Document cible.* Soit $v'$ la valeur obtenue en insérant dans $v$, à chaque emplacement, les tableaux $A_i$ qui lui sont affectés, comme autant d'éléments, dans l'ordre où les $X_i$ apparaissent dans $u$. Soit $v''$ la valeur obtenue en aplatissant ces $k$ tableaux dans leur parent. Alors $v'' \in [\![T]\!]$ : on n'a fait qu'ajouter à des tableaux non bornés de $v$ des éléments de type $\rho_i$, inclus dans leur type d'éléments (condition 1).

*Transport.* On applique le lemme 5 à $u$, avec les nœuds $X_i$, et à $v'$, avec les nœuds insérés $y_i$. Les sous-arbres sont égaux par construction. Pour $i \ne j$ :

- si $\varepsilon_i = \varepsilon_j$, alors $\mathrm{ppac}(X_i, X_j)$ n'est pas un objet (condition 2) ; c'est un tableau, comme le parent commun de $y_i$ et $y_j$, et l'ordre est le même par construction ;
- sinon le ppac de $y_i$ et $y_j$ est celui des deux emplacements, et les conditions 2 et 3 donnent la nature et l'ordre.

Tous les nœuds de $v$ sont hors des sous-arbres marqués de $v'$. Donc $d(u, v') \le |u|^\circ + |v| + 6k$, puis $d(u, v'') \le |u|^\circ + |v| + 7k$.

*Borne uniforme.* $|u|^\circ$ est la taille du squelette, $v$ ne dépend que du squelette, et les squelettes sont en nombre fini. $\square$

## 7. Décidabilité et conséquences

Le théorème ramène la finitude de $H$ à la condition (C), mais (C) demande l'existence d'un document $v$ de $T$ parmi une infinité. Cette section montre qu'une recherche finie suffit.

### 7.1 Hypothèse sur les scalaires

Les types scalaires sont des ensembles quelconques de scalaires. Pour calculer, on suppose qu'ils sont **effectifs** : étant donnés des types scalaires $s_1, \dots, s_p$, on sait décider, pour chaque partie $I$ de $\{1, \dots, p\}$, si l'ensemble des scalaires qui sont dans les $s_i$ pour $i \in I$ et hors des $s_i$ pour $i \notin I$ est vide, et en exhiber un élément sinon. Ces ensembles non vides sont les **atomes**. L'hypothèse vaut pour les types scalaires usuels de JSON Schema : `type`, `enum`, `const`, intervalles numériques, et chaînes décrites par une expression régulière.

### 7.2 Inclusion des types

**Lemme 7.1.** Sous l'hypothèse de la section 7.1, on peut décider si $[\![\rho]\!] \subseteq [\![\theta]\!]$ pour deux types $\rho$ et $\theta$ de $\mathcal{J}_1$.

*Preuve.* On prend les atomes des types scalaires qui figurent dans $\rho$ et $\theta$. Deux scalaires d'un même atome appartiennent aux mêmes types scalaires de $\rho$ et de $\theta$ : remplacer chaque scalaire d'un document par son atome ne change pas son appartenance aux sous-types de $\rho$ et de $\theta$. Comme chaque atome est non vide, $[\![\rho]\!] \subseteq [\![\theta]\!]$ si et seulement si l'inclusion vaut entre les ensembles d'arbres abstraits ainsi obtenus. Ces arbres ont des étiquettes dans un ensemble fini : les atomes, une étiquette pour les tableaux, et une étiquette par ensemble de clés de $\rho$ pour les objets, les enfants d'un objet étant rangés dans un ordre fixé des clés. Un document de $\rho$ n'a que des clés de $\rho$, ce qui suffit pour décider l'inclusion. Sur cet alphabet, chaque type de $\mathcal{J}_1$ définit un langage régulier d'arbres d'arité quelconque, reconnu par un automate de haies non déterministe dont les états sont les sous-types de $\rho$ et de $\theta$. La suite des éléments d'un tableau $\mathrm{arr}(\tau)[m, M]$ forme le langage régulier $\tau^m \tau^{\le M - m}$, ou $\tau^m \tau^*$ si $M = \infty$, sur l'alphabet des états ; un objet est une suite fixée d'états, une par clé présente, dans l'ordre des clés ; une union est une réunion. L'inclusion de deux tels langages est décidable (Comon et al., *Tree Automata Techniques and Applications*, chapitre 8, *Automata for Unranked Trees*). Comme les types ne sont pas récursifs, on pourrait aussi la décider par une récurrence directe sur les types. $\square$

### 7.3 Élagage

Notations, pour un type $\tau$ de $\mathcal{J}_1$ :

- $\mathrm{prof}(\tau)$ est le nombre maximal de conteneurs emboîtés dans un document de $\tau$ : $0$ pour un scalaire, $1 + \mathrm{prof}(\tau')$ pour $\mathrm{arr}(\tau')[m, M]$, $1 + \max_i \mathrm{prof}(\tau_i)$ pour un objet, le maximum des deux pour une union ;
- $\mu(\tau)$ est la taille minimale d'un document de $\tau$ : $1$ pour un scalaire, $1 + m\,\mu(\tau')$ pour $\mathrm{arr}(\tau')[m, M]$, $1$ plus la somme des $\mu$ des propriétés requises pour un objet, le minimum des deux pour une union ;
- pour $T$, on note $\mu_T$ le maximum de $\mu$ sur les sous-types de $T$, $b_T$ le maximum des longueurs minimales $m$ de ses tableaux, et $c_T$ le nombre maximal de propriétés requises d'un de ses objets.

**Lemme 7.2 (élagage).** Si un squelette à $k \ge 1$ tableaux de premier niveau satisfait (C) avec un document typé $v$ de $T$ et des emplacements $\varepsilon_1, \dots, \varepsilon_k$, il satisfait (C) avec un document typé $v'$ de $T$ de taille au plus
$$B(T, k) = k \cdot \mathrm{prof}(T) \cdot \bigl(1 + (b_T + c_T)\, \mu_T\bigr),$$
dont les clés sont celles de $T$ et dont chaque scalaire est un représentant fixé d'un type scalaire de $T$.

*Preuve.* On insère une feuille virtuelle à chaque emplacement. L'**épine** de $v$ est l'ensemble des nœuds qui ont une feuille virtuelle pour descendant ; ce sont des conteneurs, dont la racine. On construit $v'$ de la racine vers les feuilles, chaque nœud de l'épine gardant son type.

- Un objet de l'épine garde ses propriétés dont la valeur est dans l'épine. Chaque autre propriété requise reçoit pour valeur un document de taille minimale de son type, dont les scalaires sont des représentants fixés. Les autres propriétés optionnelles sont retirées.
- Un tableau de l'épine, de type $\mathrm{arr}(\theta)[m, M]$, garde ses éléments qui sont dans l'épine, dans le même ordre, et perd les autres. Chaque emplacement de ce tableau est placé juste avant le premier élément gardé qui le suivait, ou après le dernier élément gardé s'il n'y en a pas. On ajoute enfin, après tous les éléments et emplacements, des documents de taille minimale de $\theta$ jusqu'à atteindre $m$ éléments.

*$v'$ est un document typé de $T$.* Les objets ont leurs propriétés requises et seulement des clés permises. Un tableau garde $e$ éléments de l'épine, avec $e \le n \le M$ où $n$ est sa longueur dans $v$, et en a $\max(e, m)$ après remplissage : c'est au moins $m$ et au plus $M$. Les autres nœuds sont des documents de leur type ; un document ajouté peut suivre une autre branche d'union que la valeur qu'il remplace, ce qui est sans effet puisqu'il ne porte aucun emplacement.

*(C) reste vraie.* Les tableaux qui portent les emplacements sont dans l'épine et gardent leur type : ils restent non bornés, avec le même type d'éléments, d'où la condition 1. Les nœuds de l'épine gardent leurs relations de parenté, et les éléments gardés d'un tableau gardent leur ordre ; deux emplacements distincts de $v$ ont donc dans $v'$ le même plus petit ancêtre commun, de même nature, et le même ordre, sauf s'ils deviennent égaux. Cela n'arrive que pour deux emplacements d'un même tableau $P$. Leur ppac dans $v$ est alors $P$, un tableau : par la condition 2, satisfaite dans $v$, les tableaux $X_i$ et $X_j$ correspondants n'ont pas un objet pour ppac. C'est donc la condition 3 qui les concerne, et elle permet l'égalité. Les conditions 2 et 3 restent vraies.

*Taille.* Le chemin de la racine à une feuille virtuelle passe par au plus $\mathrm{prof}(T)$ conteneurs : l'épine a au plus $k \cdot \mathrm{prof}(T)$ nœuds. Chacun ajoute au plus $c_T$ documents minimaux s'il est un objet, au plus $b_T$ s'il est un tableau, chacun de taille au plus $\mu_T$. $\square$

### 7.4 Théorème

**Théorème 7.3 (décidabilité).** Sous l'hypothèse de la section 7.1, on peut décider, étant donnés deux schémas $R$ et $T$ de $\mathcal{J}_1$ (donc bien formés : types scalaires non vides, $m \le M$, clés distinctes), si $H(R, T)$ est fini. Dans ce cas, on peut calculer la borne de la section 0.

*Preuve.* D'après le théorème de la section 4, $H(R, T)$ est fini si et seulement si tout squelette de $R$ satisfait (C). Les squelettes de $R$ sont en nombre fini et s'énumèrent en suivant la syntaxe de $R$ : un choix de branche à chaque union, un choix de présence pour chaque propriété optionnelle, une longueur entre $m$ et $M$ pour chaque tableau borné, un trou pour chaque tableau non borné rencontré hors des éléments d'un autre ; les scalaires sont effacés. Un squelette sans tableau de premier niveau satisfait (C), puisque $T$ a un document. Pour un squelette à $k \ge 1$ tableaux, le lemme 7.2 ramène (C) à une recherche parmi les documents typés de $T$ de taille au plus $B(T, k)$, aux clés de $T$ et aux scalaires représentants, que l'hypothèse de la section 7.1 permet de choisir : ces documents, munis de tous leurs typages, sont en nombre fini et s'énumèrent en suivant la syntaxe de $T$. Pour chacun, les emplacements possibles sont en nombre fini ; la condition 1 se décide par le lemme 7.1, et les conditions 2 et 3 se lisent sur le document. Les documents trouvés pour chaque squelette donnent la borne de la section 0. $\square$

Telle qu'elle est décrite, la procédure est doublement exponentielle dans le pire cas. Le nombre de squelettes et la borne $B(T, k)$ peuvent être exponentiels en la taille des schémas, les longueurs étant écrites en base 10 et emboîtées ; le nombre de documents de taille au plus $B(T, k)$ est exponentiel en $B(T, k)$ ; le test d'inclusion du lemme 7.1 est lui-même exponentiel. Elle n'est pas formalisée en Lean.

**Proposition 7.4 (borne inférieure).** Décider si $H(R, T)$ est fini est coNP-difficile, même pour des schémas dont les scalaires sont des constantes.

*Preuve.* Soit $\theta$ un type sans tableau non borné. Pour $R = \mathrm{arr}(\rho)$ et $T = \mathrm{arr}(\theta)$, le seul squelette de $R$ est un trou de type $\rho$ à la racine. Dans un document de $T$, le seul tableau non borné est la racine, de type d'éléments $\theta$. La condition (C) se réduit donc à $[\![\rho]\!] \subseteq [\![\theta]\!]$, et $H(R, T)$ est fini si et seulement si $[\![\rho]\!] \subseteq [\![\theta]\!]$.

On réduit la validité d'une formule en forme normale disjonctive $\varphi = t_1 \vee \dots \vee t_q$ sur les variables $x_1, \dots, x_n$, problème coNP-complet. On supprime d'abord les termes contradictoires, qui contiennent une variable et sa négation, ainsi que les littéraux répétés. S'il ne reste aucun terme, $\varphi$ n'est pas valide, et l'on produit $\rho$ ci-dessous avec $\theta = \mathrm{obj}\{y : 0\}$, où $y$ est une clé requise neuve : aucun document de $\rho$ n'a la clé $y$, donc l'inclusion est fausse. Soit $\rho = \mathrm{obj}\{x_1 : 0^{\,\mathrm{opt}}, \dots, x_n : 0^{\,\mathrm{opt}}\}$ : ses documents sont les objets dont l'ensemble des clés est une partie quelconque de $\{x_1, \dots, x_n\}$, c'est-à-dire une valuation. Pour chaque terme $t_j$, soit $\theta_j$ l'objet fermé dont les propriétés requises sont les variables positives de $t_j$, les propriétés optionnelles les variables qui n'apparaissent pas dans $t_j$, et qui n'a pas les variables négatives. Un document de $\rho$ est dans $\theta_j$ si et seulement si sa valuation satisfait $t_j$. Avec $\theta = \theta_1 \cup \dots \cup \theta_q$, on a $[\![\rho]\!] \subseteq [\![\theta]\!]$ si et seulement si $\varphi$ est valide. La construction est polynomiale. $\square$

L'écart entre cette borne inférieure et la procédure de la section 7.4 reste à combler.

### 7.5 Autres conséquences

- **Borne.** $H(R, T) \le \max (|S|^\circ + |v_S| + 7k_S)$ sur les squelettes. Elle est grossière : pour $\mathrm{arr}(\mathrm{arr}(\mathrm{int}))[0,3] \to \mathrm{arr}(\mathrm{int})$ elle donne 23 alors que $H = 3$.
- **Valeur exacte de $H$.** Le théorème ne la donne pas. Elle est traitée à part, par réduction à l'inclusion de $R$ dans une boule de rayon $K$ autour de $T$ ; ce travail n'est pas encore versé au dépôt.
- **Vérification empirique.** Avant la preuve, l'énoncé a été testé par force brute, avec des scripts de travail non versés au dépôt : 34 paires de schémas choisies à la main et 450 paires tirées au hasard ; 407 accords, aucun désaccord, 10 cas indécis et 67 abandons. Conditions des tirages : schémas de profondeur au plus 2, tableaux d'au plus 6 éléments, distance plafonnée à 6, 40 secondes par paire ; 30 des 450 paires contiennent une union. Le test de (C) y cherchait des documents réduits de $T$, mais par une construction voisine et non identique à celle du lemme 7.2, et n'éprouvait l'inclusion des types que sur des tableaux de longueur bornée.
- **Test direct de l'élagage.** Le relecteur de la section 7 a construit l'élagage du lemme 7.2 sur environ 2,25 millions de cas : types de $\mathcal{J}_1$ tirés au hasard, de profondeur au plus 3, avec unions et propriétés optionnelles, longueurs minimales 0 à 2 ; documents typés d'au plus 10 ou 11 nœuds, tableaux non bornés d'au plus 3 éléments ; 2 ou 3 emplacements, tirés pour 15 % des combinaisons. Chaque document élagué est valide, de taille au plus $B(T, k)$ (au plus 83 % de la borne), ses emplacements restent dans des tableaux non bornés de même type, et chaque relation exigée par (C) entre deux emplacements est conservée : aucune exception. La réduction de la proposition 7.4 a été éprouvée sur 230 formules à trois variables, et le test d'inclusion sur 400 paires de types, sans désaccord. Ces scripts ne sont pas versés au dépôt.

## 8. Formalisation en Lean

Le dossier `formal/` contient une preuve vérifiée par Lean 4 (version fixée dans `formal/lean-toolchain`, sans bibliothèque externe, environ 7 300 lignes). Elle compile sans aucune preuve admise, et `finitude` ne dépend que des axiomes standard (`propext`, `Quot.sound`, `Classical.choice`) :

```lean
theorem finitude {R T : Ty} (hR : R.WF) (hT : T.WF) : FiniteDist R T ↔ CondC R T
```

Deux conséquences concrètes y sont prouvées : la distance de « tableau de scalaires » à `{0: tableau de scalaires}` est finie (`wrap_finite`), celle de `{0: tableau de scalaires, 1: tableau de scalaires}` à « tableau de scalaires » est infinie (`merge_infinite`).

### 8.1 Correspondance

| Preuve papier | Lean |
|---|---|
| Lemmes 0 et 1 | `Step.occ`, `Step.lca`, `Steps.occ`, `Steps.lca` (`Container.lean`) ; les nœuds suivis sont des trous |
| Lemme 2 (éléments intacts) | `Steps.lift_plug` (`LiftPlug.lean`) : chaque élément est un trou ; une opération qui touche un élément « bouche » ce trou, et au plus $K$ trous sont bouchés |
| Lemme 3 (séparations) | `sib_run` (`Siblings.lean`) |
| Corollaire 4 | `clean_window`, `sibs_window` (`Siblings.lean`) |
| Lemme 5 (transport) | `transport` (`Transport.lean`), par `Rep.norm` (`Norm.lean`), `Nrm.uniq` (`Uniq.lean`) et `Rep.rekey` (`Realize.lean`) |
| Squelettes en nombre fini | `Skel.enum` (`Enum.lean`) |
| Un document de $R$ est un squelette rempli | `Mem.cover` (`Cover.lean`) |
| Section 5 | `witnesses`, `rep_window`, `Skel.sound` (`Witness.lean`), `recv_of_windows` (`RecvWindows.lean`), `necessity` |
| Section 6 | `Steps.bind` (`Subst.lean`), `Rep.fill_bind` (`Receiver.lean`), `sufficiency` |

### 8.2 Différences de formulation

- **La condition.** `CondC R T` demande, pour chaque squelette de $R$, un *receveur* de $T$ de même forme. Un squelette remplace chaque tableau de premier niveau par un trou. Un receveur est une valeur à trous telle que, quelles que soient les suites d'éléments du bon type versées dans ses trous, le résultat est un document de $T$ ; « de même forme » veut dire mêmes trous, réunis par des conteneurs de même nature et dans le même ordre. Cette exigence sémantique remplace l'inclusion des types et le caractère non borné du tableau qui porte l'emplacement. L'équivalence de `CondC` et de (C) n'est pas prouvée directement. Elle découle des deux théorèmes, qui caractérisent la même propriété, pourvu que la preuve papier soit juste et que les définitions de Lean disent ce qu'on veut (section 8.4).
- **Le receveur de la nécessité.** Lean remet un trou *à la place* du premier élément de chaque plage, et non à côté. La plage doit donc dépasser aussi les longueurs minimales figurant dans $T$ : l'élément retiré ne doit pas faire passer un tableau sous son minimum. Constantes de Lean : plages de longueur $\ell = b + 2 + 2 r_{\max}$, où $b$ majore les bornes finies de $T$ et $r_{\max}$ la longueur des blocs de témoins ; tableaux de longueur $N r_i$ avec $N = (3K + 1)\ell + m_{\max}$.
- **Le comptage.** Lean compte des positions défectueuses (au plus $K$ éléments bouchés et $2K$ paires séparées) plutôt que des paires, d'où $3K + 1$ blocs au lieu de $4K + 1$ plages.
- **La suffisance.** Lean transporte directement le squelette vers le receveur, valeurs à trous, puis substitue le contenu des tableaux de part et d'autre (`Steps.bind`) et aplatit (`Rep.fill_bind`). C'est la construction de la section 6, avec $v'$ et $v''$.
- **Les typages.** `CondC` porte sur tous les squelettes, c'est-à-dire sur tous les typages, comme (C) porte sur tous les documents typés (remarque 1 de la section 4).
- **La longueur minimale d'un trou** est enregistrée (`Hole.min`) mais `Recv` ne s'en sert pas : un receveur doit accepter toute suite, même plus courte que le minimum de $R$, même vide. C'est sans conséquence, un receveur pouvant contenir des éléments fixes : l'audit prouve ainsi, en passant par `finitude`, que la distance de « tableau de scalaires » à « tableau d'au moins trois scalaires » est finie, avec le receveur `[null, null, null, □]`.
- **Deux lectures d'un trou.** Dans un squelette, un trou tient la place d'un tableau entier. Dans un receveur, un trou placé parmi les éléments d'un tableau y déverse sa suite ; placé ailleurs, par exemple comme valeur d'une propriété, il vaut le tableau de sa suite, ce qui revient à `[□]`.
- **Regroupements extrêmes.** Lean permet de regrouper un segment vide ou une sélection vide de propriétés, ce qui revient à ajouter `[]` ou `{}` (E2), et de regrouper toutes les propriétés, ce qui revient à emballer (E4). Le coût est 1 dans les deux lectures : la distance est la même.
- **Les clés** sont des entiers naturels, et un objet est une fonction partielle des clés vers les valeurs. Les documents de $R$ et de $T$ ont un nombre fini de clés, bornées par les listes de propriétés des schémas, et les opérations conservent cette finitude ; le théorème n'en dépend pas.
- **Les squelettes** gardent leurs scalaires ; ils sont effacés seulement pour l'énumération (`Sh.eraseSc`).

### 8.3 Ce que Lean ne garantit pas

- **La décidabilité.** La section 7 n'est pas formalisée.
- **La borne explicite.** La normalisation de Lean coûte au plus $4|s|^2$ opérations (`Sh.nbnd`), et non $|w|^\circ + 2n$. Lean prouve la finitude, pas la borne linéaire des sections 0 et 7, qui ne repose que sur la preuve papier.
- **Les définitions.** Lean garantit le théorème tel qu'il est énoncé avec ses définitions. Qu'elles disent ce que l'on veut se vérifie par lecture : `formal/README.md` donne l'ordre de lecture.
- **Les hypothèses.** Le théorème suppose $R$ et $T$ bien formés (types scalaires non vides, bornes cohérentes, clés d'objet distinctes). La nécessité n'utilise pas l'hypothèse sur $T$ ; la décomposition d'un document en squelette rempli utilise celle sur $R$.

### 8.4 Audit des définitions

Un auditeur indépendant (un agent chargé de chercher en quoi l'énoncé formel pourrait être faux, vide ou plus faible qu'annoncé) a lu les définitions et l'énoncé, et fait des essais dans une copie privée du projet. Il n'a trouvé aucun écart qui rende le théorème faux ou vide ; les divergences qu'il signale sont celles de la section 8.2. Ce qu'il a vérifié dans Lean :

- les axiomes de `finitude`, `necessity`, `sufficiency`, `wrap_finite` et `merge_infinite` sont `propext`, `Quot.sound` et `Classical.choice` ; aucun `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque` ni `partial` dans le projet ; la compilation à partir de zéro ne donne que deux avertissements de variables inutilisées ;
- des faits de contrôle : déballer et emballer coûtent 1 ; un renommage concret ; aucune opération ne change un scalaire en lui-même ; on ne peut pas retirer un trou d'un tableau, mais on peut l'emballer ; `FiniteDist T T` pour tout $T$ ; tout schéma bien formé a un document ;
- deux instances obtenues par `finitude` : la distance de « tableau de scalaires » à « scalaire » est infinie ; celle de « tableau de scalaires » à « tableau d'au moins trois scalaires » est finie.

Il a comparé à la lecture les constructeurs de `Op` avec une implémentation de référence des opérations, et les a trouvés identiques, conditions sur les clés comprises. Il n'a pas relu les preuves internes, laissées au noyau de Lean, ni testé de schémas à unions qui se recouvrent.

### 8.5 Corrections apportées à la preuve papier

La confrontation avec Lean, puis la rédaction de l'article, n'ont révélé aucune erreur dans la preuve du théorème. Elles ont conduit à préciser cinq points et à corriger une remarque :

1. **Section 5** : le document adverse n'est dans $[\![R]\!]$ que si $N r_i \ge m_i$ ; la condition est maintenant écrite.
2. **Lemme 3** : le potentiel porte sur les paires de voisins dans $I$, ce qu'utilise le cas du regroupement ; l'énoncé portait sur les positions consécutives, cas particulier qui suffit au corollaire 4.
3. **Section 0** : la borne était écrite avec $v_u$, notation déjà prise en section 6 pour le document final ; elle est réécrite sur les squelettes, avec $v_S$, et le document final s'appelle $v''$.
4. **Section 5, troisième cas** : l'enfant $c$ de $P_i$ qui contient $P_j$ n'est pas $f_i$ ; c'est maintenant justifié.
5. **Section 4** : la remarque 1 dit que (C) peut être demandée pour un seul typage de chaque document.
6. **Section 2, remarque après le lemme 1** : elle disait que fusionner deux tableaux portés par deux propriétés n'est jamais une édition bornée. C'est faux si les éléments de la cible peuvent être des objets ; elle est maintenant énoncée et prouvée pour des tableaux de scalaires, comme `merge_infinite` en Lean. Erreur relevée en rédigeant l'article.

### 8.6 Points à relire en priorité

1. **Lemme 3**, cas du regroupement : l'argument repose sur la propriété d'intervalle (a), elle-même tirée du lemme 1.
2. **Lemme 5**, unicité de la forme normale : c'est l'unicité de l'arbre canonique d'un cographe.
3. **Section 5**, cas où $P_i$ est un ancêtre de $P_j$ : c'est le cas que le premier énoncé oubliait.
4. **Typage avec unions** : la section 5 vaut pour tout typage de $u$, dont $u'$ hérite, et fixe un typage de $v$ après coup ; la section 6 n'a besoin que d'un typage fixé de $v$, pour lequel les tableaux des emplacements sont non bornés.

Lean couvre ces quatre points dans sa propre formulation ; ils restent les plus délicats à vérifier pour un lecteur humain.

## 9. Antériorité

Vérification du 3 décembre 2026. Le contexte bibliographique est dans `notes/etat-de-l-art-distances-edition-arbres.md` (sections 4, 7.3 et 9).

**Question.** Le théorème se déduit-il de Bourhis, Puppis, Riveros et Staworko, *Bounded Repairability for Regular Tree Languages* (ACM TODS 2016), par un codage des documents JSON en arbres ? Existe-t-il déjà ailleurs ?

**Réponse.** Non par les codages naturels, avec une obstruction dans les deux sens. Rien d'équivalent trouvé dans la littérature consultée. Il n'y a pas de preuve qu'aucun codage ne convient.

### 9.1 Le modèle de TODS 2016

Lu : section 4 (opérations), définition 5.6 et théorème 5.7, sur le manuscrit des auteurs, pas sur la version imprimée.

- Arbres finis **ordonnés**, d'arité quelconque, étiquetés sur un alphabet fini.
- Opérations de Tai, de coût 1 : supprimer un nœud en remontant ses enfants, insérer un nœud en adoptant des enfants consécutifs, renommer. **Aucune contrainte sur les arbres intermédiaires.**
- $\mathrm{cost}(S, T) = \sup_{t \in S} \min_{t' \in T} \mathrm{dist}(t, t')$, la même quantité que $H$.
- Théorème 5.7 : $\mathrm{cost}(S, T) < \infty$ si et seulement si tout arbre de synopsis primitif de $S$ est couvert par un arbre de synopsis de base de $T$. La couverture demande l'inclusion des langages de contextes, la préservation de l'ordre postfixe et celle de la relation d'ancêtre pour les composantes non horizontales.

### 9.2 Pourquoi ce n'est pas un corollaire

On code un document JSON par un arbre à nœuds objet, tableau, clé et scalaire. Les deux coûts divergent alors dans les deux sens.

| Paire de schémas | Modèle de TODS 2016, sur le codage | Ce modèle |
|---|---|---|
| `{a: tableau de scalaires, b: tableau de scalaires}` → `tableau de scalaires` | **borné** : 5 éditions (renommer l'objet en tableau, supprimer les deux nœuds clés et les deux nœuds tableaux) | **infini** (lemme 1 ; `merge_infinite` en Lean) |
| `{a: A, b: B, c: C}` → `{x: {a: A, c: C}, b: B}`, avec $A$, $B$, $C$ non bornés | **infini** : les éditions préservent l'ordre postfixe, et $B$ se trouve entre $A$ et $C$ au départ mais pas à l'arrivée | **1** (regrouper `a` et `c`) |
| Renommer une clé en changeant son rang parmi les clés triées | **infini**, pour la même raison | **1** |

- La première ligne vient de ce que leurs réparations passent par des arbres qui ne sont pas des documents JSON. Ce modèle l'interdit.
- Les deux autres viennent de ce que leurs arbres sont ordonnés, alors que les propriétés d'un objet ne le sont pas. Fermer les langages par permutation des enfants ne suffit pas : l'adversaire choisit l'ordre. Fixer un ordre ne suffit pas non plus.
- Des étiquettes portant du contexte ne réparent pas le codage : du point de vue d'un élément, la fusion interdite et le déballage permis sont le même événement local, et une étiquette qui voit les voisins change à chaque ajout de feuille.

Les deux conditions ne s'impliquent pas : la condition (C) est plus forte sur la nature du conteneur commun, qui n'a pas d'équivalent dans la couverture, et plus faible sur l'ordre entre propriétés d'un objet.

### 9.3 Ce qui est commun

Le théorème est un **analogue** de celui de TODS 2016, avec la même idée directrice : ce qui se répète sans borne dans le départ doit être couvert, tel quel, par ce qui se répète sans borne dans la cible. Les lemmes se correspondent (éléments intacts et séparations d'un côté, leur *Claim 1* et leur lemme 6.10 de l'autre ; lemme de transport et leur lemme 6.1). Sans récursion, les composantes non horizontales n'existent pas, ce qui rend ce cas structurellement plus simple que le leur. Leur résultat couvre les langages réguliers récursifs, avec une complexité coNEXPTIME-complète.

### 9.4 La distance elle-même

- La hiérarchie connue des distances d'édition d'arbres (Tai, contrainte de Zhang, *structure-respecting*, moins contrainte, alignement, etc.) définit toutes ses classes par la **forme** des plus petits ancêtres communs, jamais par leur **nature** (thèse de Kuboyama, 2007, lue par un agent).
- La distance $d$ préserve la nature et l'ordre des ancêtres communs des nœuds conservés, pas leur forme : elle se place hors de cette hiérarchie.
- JEDI (Hütter et al., SIGMOD 2022) impose la contrainte de Zhang et n'a ni emballage ni regroupement à coût constant.

### 9.5 Travaux postérieurs

D'après les listes de citations d'OpenAlex (métadonnées) :

- TODS 2016 n'aurait que deux articles citants. Le seul prolongement trouvé est Cheon, Han, Ko et Salomaa, *The Relative Edit-Distance Between Two Input-Driven Languages* (DLT 2019) : langages à pile visible, décision pour un seuil donné, pas de caractérisation de la finitude ;
- les distances entre langages d'arbres de Ko, Han et Salomaa portent sur les deux arbres les plus proches, et non sur le pire cas ;
- sur JSON Schema, on trouve des tests d'inclusion et des scores de similarité, mais aucune question du type « tout document de $A$ se transforme-t-il en document de $B$ en un nombre borné d'éditions ? ».

### 9.6 Limites de cette vérification

- Aucune preuve qu'un codage non naturel ne ramène ce théorème au leur.
- Section 7 et annexe de TODS 2016 non lues ; version imprimée non consultée ; version ICDT 2012 non relue.
- Listes de citations de Google Scholar et de DBLP non ouvertes ; couverture d'OpenAlex incomplète.

### 9.7 Sources

- Bourhis, Puppis, Riveros, Staworko, TODS 2016 (manuscrit des auteurs) : https://criveros.ing.uc.cl/papers/tods16.pdf
- Kuboyama, *Matching and Learning in Trees*, thèse, Université de Tokyo, 2007 : https://tk.cc.gakushuin.ac.jp/doc/kuboyama2007phd.pdf
- Hütter, Augsten, Kirsch, Carey, Li, JEDI, version étendue : https://arxiv.org/abs/2201.08099
- Cheon, Han, Ko, Salomaa, DLT 2019 : https://link.springer.com/chapter/10.1007/978-3-030-24886-4_9 (résumé seulement)
