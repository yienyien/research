# Guide de style — thèse 2026 (correction de forme)

Ce guide est lu par tous les agents de correction. Il s'applique à `thesis/chapters/*.tex`, `thesis/appendices/*.tex`, `thesis/frontmatter/abstract.tex` et `titlepage.tex`. En cas de conflit avec une habitude personnelle, le guide gagne. En cas de cas non couvert : trancher au plus simple, et le remonter dans le rapport (« terme absent du glossaire »).

Les comptes ci-dessous sont des occurrences dans les 13 fichiers de texte à l'état `thesis-2009` (grep sur le source `.tex`, code des listings et commentaires inclus : ce sont des ordres de grandeur).

## 0. Ne pas toucher

1. Aucun changement de fond : énoncés, définitions, théorèmes, formules (tout ce qui est en mode mathématique, y compris `\code{...}`, `$...$`, `eqnarray`, `displaymath`, `inferenv`), algorithmes, données, fichiers de figures.
2. Le **code** des `lstlisting` : seuls les blancs entre balises ou instructions peuvent changer (voir section 5). Jamais à l'intérieur d'une chaîne, d'une valeur d'attribut ou d'un nœud texte.
3. `common/notation.sty`, `thesis/frontmatter/license.tex`, `thesis/preamble.tex` (sauf l'agent de la phase 1).
4. Les clés `\label{}`, les cibles `\ref{}`, les clés `\cite{}` (sauf fusions décidées par l'harmonisation), les noms de macros, de fichiers, d'identifiants, les noms propres, les titres d'ouvrages cités, les citations en anglais.
5. Les lignes de **commentaire** (`% ...`) : on ne les corrige pas (non imprimées).
6. Corriger, ne pas réécrire : orthographe, grammaire, accords, conjugaison, ponctuation, typographie. Ne reformuler qu'une phrase agrammaticale ou inintelligible, en gardant exactement le sens. Si une correction peut changer le sens : ne pas l'appliquer, la remonter comme « incertaine ».
7. Éditer avec l'outil Edit seulement ; aucune commande git qui change l'état.

## 1. Typographie

Configuration : LuaLaTeX, `babel` (french), `csquotes`, `microtype`. Vérifié par un essai de compilation : babel insère lui-même l'espace avant `: ; ! ?` (que l'on tape `mot:` ou `mot :`, le PDF est identique) et l'espace à l'intérieur des guillemets.

### 1.1 Guillemets
- Tout guillemet français s'écrit `\enquote{...}`. Jamais `«` `»` tapés, jamais `` `` `` `` ''`` `` ni `"..."` dans le texte français.
  - Occurrences à convertir : `dynamique.tex:9` (« à chaud »), `etatdelart.tex:105`, `contexte.tex:115, 697, 701`, `proto.tex:131, 186` (``...'').
- Guillemets imbriqués : `\enquote{... \enquote{...} ...}` (csquotes produit « ... “...” ... »).
- Aucune espace tapée à l'intérieur de `\enquote{}`.
- Une citation en anglais dans le texte français reste en anglais, entre `\enquote{}` ; un terme anglais isolé n'est pas entre guillemets mais en italique (1.7).
- Résumé anglais (`abstract.tex`) : guillemets anglais (``...'' ou `\enquote{}` sous `\begin{otherlanguage}{english}`) ; ne pas y mettre de guillemets français.

### 1.2 Espaces insécables
- Avant `; : ! ?` : **ne rien taper de spécial** (pas de `~`, pas de `\,`). Écrire `mot :` avec une espace ordinaire ou `mot:` : même rendu, ne pas modifier pour rien. Ne jamais doubler (`mot ~:`).
- Exceptions où babel ne s'applique pas ou ne doit pas s'appliquer : URL, `\code{}`, `\verb`, `\lstinline`, listings, mode math (dans `$...$` un `:` est un symbole). Ne rien y changer.
- `~` (espace insécable tapée) est obligatoire :
  - avant `\ref`, `\cite`, `\pageref` : `figure~\ref{fig:x}`, `section~\ref{sec:y}`, `chapitre~\ref{}`, `annexe~\ref{}`, `algorithme~\ref{}`, `code~\ref{}`, `exemple~\ref{}`, `définition~\ref{}`, `étape~\ref{}` (113 `figure~\ref`, 48 `section~\ref` déjà conformes) ;
  - entre un nombre et son unité ou son objet : `12~secondes`, `3~nœuds` si la coupure gênerait ; `\,` (espace fine) entre nombre et symbole d'unité : `10\,ms`, `12\,\%`, `5\,Mo` ;
  - entre un prénom et un nom, entre « M. » et un nom, entre « p. » et un numéro de page.
- Séparateur de milliers : `\,` (`12\,345`). Ne pas toucher aux nombres dans le code, les URL et les identifiants.
- Pas d'espace avant `,` et `.` ; une seule espace après. Les 13 ` ,` et 2 ` .` constatés dans le texte (hors math) sont des fautes (exemple : « service de transport urbain . » `contexte.tex`).

### 1.3 Majuscules accentuées
- Écrire `É`, `À`, `È` en UTF-8 : jamais `\'E`, `\'e` en début de mot, `\`A`.
- À remplacer (rendu inchangé) : `\'Etat` -> `État` (`etatdelart.tex:1`), `\'Eléments` -> `Éléments` (`contexte.tex:299`), `\'Echange` -> `Échange` (`transformation.tex:656`), `\'Element` -> `Élément` (`etatdelart.tex:368`), `\'Evidemment` -> `Évidemment` (`proto.tex:231`), 5 × `\`A` -> `À` (`model.tex:481`, `optimisation.tex:16, 984`, `transformation.tex:196`, `proto.tex:702`).
- Ligatures : `œ` s'obtient par les macros du préambule, à ne pas remplacer : `\oeuvre` (consomme l'espace suivante : `mise en \oeuvre du ...`), `\noeuvre` (sans espace, avant une ponctuation), `\noeud`, `\nnoeud`, `\noeuds`, `\nnoeuds`, `\coeur`. Ne jamais taper `noeud` ou `oeuvre` à nu dans le texte : écrire la macro (ou `n\oe{}ud`). Typé à nu : 3 cas.
- Trait d'union et apostrophe : apostrophe droite `'` dans le source (déjà le cas), `microtype` et la police fournissent le rendu.

### 1.4 Points de suspension, abréviations
- Points de suspension : `\ldots` (un seul bloc, rien à taper autour), pas `...` ; « etc. » toujours avec un seul point, jamais « etc... » ni « etc.… » (`etc...` : 1 cas) ; pas de `\ldots` après « etc. ».
- Abréviations : « c.-à-d. » (écrit en toutes lettres « c'est-à-dire » dans le texte courant : 33 × « c'est-à-dire », 1 × « c'est à dire » à corriger ; l'abréviation seulement entre parenthèses ou dans un tableau) ; « p. ex. » (pas « e.g. », « ex. », « par ex. ») ; « cf. » sans majuscule ; « resp. » ; « p. » et « pp. » pour les pages ; « n° » par `\no` (babel-french).
- Locutions latines invariables, en romain, sans accent : « a priori » (3 × « à priori » à corriger), « a posteriori ».
- « Figure », « section », « chapitre », « annexe », « algorithme », « code » : minuscule dans le texte devant `~\ref`. Majuscule seulement en début de phrase. En début de phrase préférer reformuler le moins possible : `Figure~\ref{...}` est permis.
- Sigles : toujours en majuscules (`XML`, `XSLT`, `WSDL`, `SOAP`, `BPEL`, `BPMN`, `UML`) ; défini à la première occurrence du chapitre quand il n'est pas courant (`arbre de syntaxe abstraite (AST)`).

### 1.5 Nombres et unités
- Virgule décimale dans le texte français (`0,42`) ; dans le mode math ou les résultats tabulés tels quels, on laisse. Le point décimal reste dans le code, les URL, les versions logicielles (`XSLT 2.0`).
- Unités en toutes lettres dans le texte courant (« 29 secondes »), symbole avec `\,` dans les tableaux et légendes (`10\,ms`).
- Pourcentage : `12\,\%`.
- Ordinaux : `\ier{}`, `\ieme{}` de babel-french (`1\ier{}`) ou en toutes lettres (« premier »), pas de « 1er » tapé à plat.

### 1.6 Tirets, listes, majuscules de titres
- Intervalle : tiret demi-cadratin `--` (`pages 12--15`), sans espace. Incise : demi-cadratin avec espaces insécables `~-- ... ~--` ou virgules ; pas de `-` isolé comme tiret (« ProcessShop - Un prototype » -> `ProcessShop~: un prototype intégrateur`). Trait d'union seulement pour les mots composés.
- Listes (`itemize`, `enumerate`, `description`) :
  - phrase d'introduction terminée par `:` ;
  - items-phrases : majuscule initiale, point final ;
  - items-fragments : minuscule initiale, `;` à la fin de chaque item, `.` au dernier ;
  - une même liste garde un seul régime ; pas de « et » ni « ou » final avant le dernier item.
- Titres (`\chapter`, `\section`, `\subsection`, `\paragraph`, légendes) : majuscule au premier mot seulement ; les noms propres, sigles et noms anglais de méthodes gardent leur casse (« La composition de services Web », « Similarity Flooding », « Halstead Effort »). **Pas de majuscule à chaque mot** (corriger « Services Web » dans « La composition de Services Web »). Pas de point final.
- Légendes de figures, tableaux, algorithmes, listings : français, majuscule initiale, **pas de point final** (la plupart des légendes actuelles se terminent par un point : le retirer, y compris `Exemple de XML Schema.`).

### 1.7 Italique et gras
- `\emph{...}` pour : un terme défini (première occurrence), un terme anglais non traduit à sa première occurrence **par chapitre** (`\emph{endpoint}`), un titre d'œuvre. Pas d'italique pour les noms propres, les sigles, les termes que le glossaire marque « invariant » ni les noms d'outils (ActiveBPEL, Eclipse).
- `\textit` : pas d'emploi dans le texte courant (utiliser `\emph`). `\textbf` seulement pour les intertitres de paragraphe en ligne (« **Les moteurs d'exécution** ») ; garder tel quel.
- Un terme anglais fréquent et installé (`template`, `workflow`) n'est plus en italique après sa première occurrence.
- Code dans le texte : `\code{}` (en mode math : ne pas toucher), `\lstinline!..!`, `\verb|..|`, `\tvar{}`.

### 1.8 Fautes récurrentes déjà repérées (à vérifier dans tout le texte)
`rééllement` -> `réellement` ; `qui créé` -> `qui crée` (`créé` est un participe) ; `celà` ; `à priori` -> `a priori` ; `clef` -> `clé` ; `SamartUTP` -> `SmartUTP` (légende du code `code:utpJava`, `contexte.tex:~1016`) ; `Schema source`/`Schema cible` (légendes `model.tex:959, 980`) -> `Schéma source`/`Schéma cible` ; accord de « leur », « tout », participes passés après `avoir` ; absence d'accent sur les majuscules.

## 2. Glossaire des graphies fixes

Tableau « terme retenu | variantes à remplacer | remarque ». Les graphies d'un mot dans une URL, une clé, un `\label`, du code, un nom de fichier, une citation ou un titre d'ouvrage ne sont jamais modifiées. Les comptes sont des ordres de grandeur.

| terme retenu | variantes à remplacer | remarque |
|---|---|---|
| service Web, services Web | service web (≈ 31), Service Web en milieu de phrase (7), Web service(s) / Web Service(s) (≈ 22) | « Web » avec majuscule, « service » en minuscule (dominant : 42 contre 31). « Web Service » seulement dans un titre d'ouvrage ou un nom de norme cité. |
| Web sémantique | web sémantique (6) | « le Web », « sur le Web » : majuscule (`Web`) partout ; « Internet » majuscule (1 × `internet`). |
| XML Schema | XML schema, XML-Schema | Nom de la recommandation W3C (invariant, sans italique). Voir ligne suivante pour le pluriel. |
| schéma XML, schémas XML | « des XML Schemas » (28) quand il s'agit des schémas d'un document ; « schema » sans accent | « XML Schema » = le langage ; « un schéma XML » = un document de schéma. Pluriel : « schémas XML ». |
| XSD | xsd en minuscule dans le texte | Sigle de l'extension/langage ; le préfixe `xsd:` dans le code ne change pas. |
| processus métier | business process (9), Processus métier en milieu de phrase (6), processus d'affaires | Dominant (123). « business process » reste seulement dans un titre ou une citation anglaise. |
| BPEL | BPEL4WS (1), `WS-BPEL` | « WS-BPEL » ou « BPEL4WS » seulement s'il s'agit du nom officiel d'une version (citation de norme). |
| BPMN | Bpmn | Sigle invariant ; `UML`, `XMI`, `YAWL` idem. |
| orchestration | chorégraphie (confusion), moteur « d'exécutions » | « moteur d'orchestration » ou « moteur d'exécution » (les deux existent ; ne pas fusionner sans raison). |
| adaptateur, adaptateurs | adapter(s) (6), adaptor | « adaptateur de données » ; `adapt` reste dans les noms de classes. |
| appariement | matching (6), matcher | « appariement de schémas ». « alignement » (2) est une autre notion : ne pas toucher. « matching » reste dans un nom de méthode cité. |
| flot de données | dataflow / DataFlow / data flow (17), flux de données | « flot de contrôle » (31), jamais « flux ». `dataflow` reste dans un identifiant ou un nom de modèle. |
| flot de contrôle | flux de contrôle, control flow | idem. |
| nœud, nœuds | noeud, noeuds (3 typés à nu) | Écrire par les macros `\noeud`, `\noeuds`, `\nnoeud`, `\nnoeuds` (voir 1.3). |
| schémagraphe | schemagraphe (26), schéma-graphe | Terme défini de la thèse ; une seule graphie accentuée, un seul mot. |
| métamodèle | méta-modèle (2) | Orthographe rectifiée : sans trait d'union. |
| métadonnées | méta-données (5) | Idem. |
| sous-arbre, sous-graphe | sousarbre, sous arbre | Trait d'union après `sous-`. |
| hyperarbre, hypergraphe | hyper-arbre, hyper-graphe (1), hyper graphe | Sans trait d'union (dominant). |
| traducteur (d'arbres / de haies) | transducteur | 129 « traducteur » : garder (terme de la thèse). |
| langage de haies | langage de hedge, hedge language | `hedge` seulement dans une citation anglaise. |
| template | patron (pour `xsl:template`), modèle de transformation | Terme XSLT, invariant et sans italique (137) ; pluriel « templates ». « patron » ne désigne que « patron de conception ». |
| XSLT | xslt, XslT, xslT | Dans le texte. Le code, les noms de fichiers et les identifiants ne changent pas. |
| WSDL, SAWSDL, SOAP, UDDI, OWL-S, WSMO, XPath | wsdl, Wsdl, Xpath | Sigles invariants ; `XPath` avec P majuscule. |
| SOA | — | Écrire « architecture orientée services (SOA) » à la première occurrence du chapitre (14 « orientée(s) service(s) » : forme retenue : « orientée services »). |
| qualité de service (QdS), qualité de composition (QdC) | QoS, qualité-de-service | Sigles français QdS et QdC définis à la première occurrence du chapitre. |
| sélection de services | choix de services (sauf titre de chapitre) | 11 occurrences ; le titre du chapitre « Choix des services » reste. |
| composition de services | composition de service (24) | Les deux graphies sont proches en nombre (22 et 24) : harmoniser vers « composition de services » quand il s'agit de la notion générale ; laisser le singulier s'il vise un seul service composé (c'est le sens). |
| Branch and Bound | Branch And Bound (4), branch and bound (9) | Nom d'algorithme en anglais : casse de titre, `and` en minuscule, sans italique (invariant). |
| programmation dynamique | — | Minuscules ; « problème du sac à dos » (6). |
| Similarity Flooding | Similarity flooding | Nom de méthode en anglais (invariant). |
| ProcessShop | Processshop, Process Shop | Nom du prototype. `SmartUTP`, `UTP`, `ActiveBPEL`, `Axis2`, `ODE` idem (jamais « Smart UTP », « Active BPEL », « Axis 2 »). |
| AST | A.S.T. | Défini : « arbre de syntaxe abstraite (AST) » à la première occurrence du chapitre. |
| balise | tag (2) | « balise XML » ; `tag` seulement dans le code. |
| en ligne / hors ligne | online, offline, on-line, off-line | « algorithme en ligne », « calcul hors ligne ». |
| logiciel | software (1) | |
| fournisseur | provider | Rôle d'un service : « fournisseur de service ». |
| intergiciel | middleware | « intergiciel » (1) ; `middleware` seulement dans une citation. |
| scénario | scenario (5), scénarios | Avec accent. |
| ad hoc | ad-hoc, Ad-hoc (5) | Invariable, sans trait d'union, y compris dans un titre : « une solution ad hoc ». |
| a priori / a posteriori | à priori (3) | Romain, sans accent. |
| c'est-à-dire | c'est à dire, c.à.d. | Plein texte ; « c.-à-d. » seulement entre parenthèses. |
| clé | clef (2) | |
| prérequis | pré-requis | |
| mise en œuvre | mise en oeuvre | Par la macro : `mise en \oeuvre` (43). |
| état de l'art | etat de l'art, Etat de l'art | Titre du chapitre : `État de l'art ...`. |
| expression régulière | expression rationnelle | 56 occurrences de « expression régulière » : garder ; « rationnel » ne s'emploie que pour « traducteur rationnel ». |
| chaîne de caractères | chaine, chaînes de caractère | Avec accent circonflexe. |
| réellement | rééllement (1) | Faute de frappe. |
| faisabilité | faisabilitée | 5 occurrences. |
| non-fonctionnel | non fonctionnel (2) | Avec trait d'union (dominant : 1 ; harmoniser). |
| à l'exécution | à l'éxécution | « à l'exécution », « à chaud », « à la volée » : locutions gardées. |
| interopérabilité | interoperabilité | |
| Eclipse, Java, Python, Axis2 | JAVA (en dehors de `language=JAVA`) | Noms propres, invariants. |
| RelaxNG | RelaxNg, RELAX NG | Nom du langage de schéma (la clé `Relaxng` ne change pas). |
| métalangage, métaheuristique, métasystème, métainformations, micromodèle, métamodélisation | méta-langage, méta-heuristique, méta-système, méta informations, micro modèle, méta-modélisation | Même règle que métamodèle : préfixe soudé. Exception : « méta-métamodèle » (lisibilité). |
| précalcul, précalculé | pré-calcul, pré-calculé | Soudé. |
| polices | fonts | Dans le texte français (liste XSL-FO). |
| PHP | php | Sigle en majuscules. |
| Turing-équivalent | Turing équivalent | Trait d'union. |
| machine à machine | machine-à-machine | Sans trait d'union (`\emph{machine à machine}`). |
| Business Process Execution Language | Business Process Executive Language | Nom officiel : « Execution ». « WS-BPEL~2.0 » pour la version de la norme (jamais « WSBPEL~2.0 », « BPEL2.0 ») ; `BPEL~2.0` seulement dans la prose courante. |
| Mots-clés, Keywords | Mots clefs, Key words | Mots-clés en minuscules, « services Web » ; `Keywords` dans le résumé anglais. |
| thésaurus | thesaurus | Accent ; pluriel invariable (« des thésaurus »). |
| WordNet | Wordnet | Dans le texte ; le nom d'un projet du corpus (`appendices/corpus.tex`) n'est pas modifié. |
| optionnalité | optionalité | Double n. |
| non-terminal, non-terminaux, non-structuré, non-fonctionnel | non terminal(aux), non structuré | Trait d'union. |
| vice versa | vice-et-versa, vice-versa | Sans trait d'union. |
| persistance | persistence | Dans la prose ; `\code{XSDMappingPersistence}`, le label et le fichier `persistence` ne changent pas. |
| espace de noms | espace de nom | |
| en termes de | en terme de | |
| de bout en bout | bout-en-bout, bout à bout | Sans trait d'union. |
| plate-forme, plates-formes | plateforme, plate-formes | Pluriel : « plates-formes ». |
| conteneur | container | Dans le texte ; l'identifiant `Container` ne change pas. |
| hyperarbre de travail | hypergraphe de travail | Terme défini en `optimisation.tex`. |
| code~\ref{...} | figure~\ref / document~\ref / programme~\ref / schéma~\ref (vers un listing) | Les légendes de listings s'impriment « Code X.Y » : renvoyer par `code~\ref{...}`. Un chapitre se cite par `chapitre~\ref`, jamais `section~\ref`. |

## 3. Citations dans le texte

- Toujours `~\cite{clé}` : espace insécable devant (248 `~\cite` déjà conformes ; 4 `\cite` précédés d'une espace ordinaire à corriger).
- La citation vient **avant** la ponctuation : `... comme le montre~\cite{x}.` (la ponctuation de la phrase vient après la citation, jamais `.~\cite{x}` ni `~\cite{x} .`).
- Plusieurs clés dans une seule commande : `\cite{a,b}`, pas `\cite{a}\cite{b}` ni `\cite{a}, \cite{b}`.
- Pas de citation en début de phrase sans sujet (« \cite{x} propose ... ») : la phrase doit avoir un sujet (« L'approche de~\cite{x} propose ... », ou « Les auteurs de~\cite{x} »). Ne reformuler que cela, rien de plus.
- `\cite` n'entre pas dans un titre de section ni une légende sauf déjà présent (« d'après \cite{...} » en légende : garder, avec `~`).
- Ne jamais changer une clé ; une fusion de doublons est faite à la phase 3 uniquement.
- Les références croisées : `~\ref{}` jamais `\ref` nu, jamais `\autoref`/`\cref` (non chargés).

## 4. Phrases, grammaire (rappels de priorité)

Sans réécrire : accord du participe passé (`les adaptateurs créés`), accords sujet–verbe avec sujet éloigné, `leur`/`leurs`, `quelque(s)`, `tout/tous`, `ce/se`, `a/à`, `ou/où`, `la/là`, `du/dû`, `peut-être`/`peut être`, `plutôt`/`plus tôt`, conjugaison au subjonctif après `bien que`, `afin que`, `pour que`, `avant que`, constructions `permet de + infinitif`, `basé sur` (accepté mais `fondé sur` si doute : ne pas modifier), virgules avant `mais`, `car`, `donc` ; supprimer les virgules entre sujet et verbe.

## 5. Extraits de code (listings)

### 5.1 Style global (défini dans `thesis/preamble.tex`)
`\lstdefinestyle{thesis}` puis `\lstset{style=thesis}` : `\ttfamily\footnotesize`, fond gris très clair, cadre simple gris, numéros de ligne gris `\tiny` à chaque ligne, `xleftmargin=20pt`, `breaklines` avec marque de continuation visible (`↪` en début de ligne repliée, `↘` en fin), mots-clés bleu, balises bleu, chaînes rouge sombre, commentaires vert italique. Langages SAWSDL, WSDL, XSD, BPEL (basés sur XML) inchangés. L'environnement `grule` restaure le style commun (`language={}`).

Ne pas redéfinir ce style dans les chapitres. Les options propres à un listing se mettent dans l'argument optionnel : `[language=BPEL, caption={...}, label=code:x]`, et seulement `numbers=none, framexleftmargin=0pt` (déjà utilisés par les petits listings sans numérotation) ou `frame=none` si nécessaire.

### 5.2 Défauts à corriger dans les sources (présentation seulement)
1. **Fuite de style** : `contexte.tex:560` (`\lstset{language=XSLT, basicstyle=\small}`) et `contexte.tex:570` (`\lstset{basicstyle=\scriptsize}`) changent le style de **tous les listings suivants** (police sans `\ttfamily`, langage XSLT). L'agent du fichier (agent 1) supprime ces deux lignes ; le listing `contexte.tex:550` garde ses options locales (`frame=none, basicstyle=\small` : remplacer `\small` par rien pour retrouver `\footnotesize`).
2. Les listings **sans `language=`** (`dynamique.tex:289, 306`) ne sont XML que par héritage de cette fuite : ajouter `language=XML`. (`model.tex:1337, 1353, 1369` sont dans `grule`, qui fixe XSLT : ne rien changer.)
3. `contexte.tex:573` et `contexte.tex:705` : `\begin{minipage}{1.\linewidth}` précédé d'une indentation de paragraphe -> débordement de 10 pt (`Overfull \hbox (10.0pt too wide)`). Ajouter `\noindent` devant `\begin{minipage}` (les autres chapitres le font déjà : `dynamique.tex:288`).
4. Tabulations : `appendices/dynamique.tex:376` (Java, 88 lignes avec tabulation) et 3 lignes de `model.tex:959-980`, 1 de `dynamique.tex:162`, 1 de `dynamique.tex:306` : remplacer chaque tabulation d'indentation par des espaces (2 espaces par niveau).

### 5.3 Légendes
- `caption={...}` en français, majuscule initiale, **pas de point final**, même style que les figures (« Exemple de XML Schema », « Composition (simplifiée) SmartUTP en BPEL »). Retirer les points finaux existants.
- Les listings sans légende (appendices, petits extraits) restent sans légende : ne pas en ajouter.
- Une légende sur plusieurs lignes dans le source reste sur plusieurs lignes : l'argument `caption={...}` ne doit pas contenir de virgule hors accolades.
- Le label garde sa clé (`label=code:xslt`).

### 5.4 Indentation (uniquement entre balises ou instructions)
- 2 espaces par niveau, jamais de tabulation. XML/XSLT/WSDL/XSD/BPEL : un niveau par balise ouvrante ; les attributs d'une balise coupée sur plusieurs lignes sont alignés sous le premier attribut, ou indentés de 4 espaces par rapport à la balise.
- Java : 2 espaces par bloc `{}`.
- On ne touche pas : le texte à l'intérieur d'une balise (nœud texte), les valeurs d'attributs, les chaînes, les URL, les espaces terminales dans une chaîne. Les espaces en fin de ligne peuvent être supprimées. **En cas de doute, laisser tel quel.**
- Ne pas ajouter ni supprimer de lignes de code ; on ne coupe une ligne que selon 5.5.

### 5.5 Longueur de ligne et coupure
- Largeur utile d'un listing pleine page (A4, `DIV=9`, corps 10 pt, police `\footnotesize` à chasse fixe, 4,2 pt par caractère) : environ 90 caractères. **Maximum : 85 caractères par ligne** (indentation comprise). Dans un `minipage` à `.5\linewidth` : ~ 40 caractères. Dans `grule` (tableau) : voir la mise en page, viser 70.
- `breaklines=true` replie automatiquement toute ligne trop longue avec une marque visible : il n'y a donc pas de `Overfull \hbox` à cause d'un listing, mais une ligne repliée est moins lisible. Couper à la main uniquement aux endroits sûrs :
  1. entre deux attributs d'une balise (retour à la ligne, aligné sous le premier attribut) ;
  2. entre deux paramètres d'un appel ou d'une déclaration Java, après une virgule hors chaîne ;
  3. avant un opérateur binaire, entre deux instructions.
- Jamais à l'intérieur d'une valeur d'attribut, d'une chaîne, d'une URL, d'un nœud texte, d'un identifiant ou d'une expression XPath. Si seule une chaîne dépasse, **laisser le repli automatique**.
- Ne pas changer `basicstyle` pour faire rentrer une ligne.

### 5.6 Listings dépassant 85 caractères à traiter (état actuel)
| fichier:ligne | langage | lignes > 85 | légende |
|---|---|---|---|
| `appendices/dynamique.tex:306` | BPEL | 2 | (aucune) |
| `chapters/contexte.tex:706` | WSDL | 1 (URL, laisser le repli) | Document WSDL pour le service Grapher |
| `chapters/contexte.tex:826` | BPEL | 6 (jusqu'à 162 car., entités `&lt;` : laisser si dans une chaîne) | Composition (simplifiée) SmartUTP en BPEL |
| `chapters/contexte.tex:1016` | Java | 1 | Composition (simplifiée) SmartUTP en Java et Axis2 |
| `chapters/dynamique.tex:415` | BPEL | 3 (jusqu'à 162 car.) | Processus UTP utilisant l'extension au langage |
| `chapters/model.tex:1402, 1418, 1440, 1469, 1504` | XSLT (dans `grule`) | 3, 2, 3, 2, 1 | (aucune, tableaux de règles) |

## 6. Remontées demandées aux agents

Chaque agent termine par un rapport structuré : (a) termes absents du glossaire tranchés, avec le choix fait ; (b) phrases laissées en l'état car le sens est incertain (fichier:ligne, phrase, correction envisagée) ; (c) incohérences de fond rencontrées (non corrigées) ; (d) listings modifiés (fichier:ligne, nature du changement) ; (e) cas où ce guide est ambigu ou se contredit.
