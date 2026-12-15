# New Hard order 6 — bilans badań na 15 grudnia 2026

**Status: nierozwiązany globalnie.** Nie zmieniono ciągu, danych,
założeń ani wcześniejszych dowodów. Przegląd dotyczy New Hard,
nie Former Hard ani innych ciągów z bazy MIT. Dokument scala
wyniki, które były rozproszone w dwóch repozytoriach. Indeks
RESEARCH_INVENTORY_20261215.json zawiera wszystkie 85 katalogów
audytów starszego projektu oraz dokumentację i pliki Lean
z bieżącego katalogu. Jest inwentarzem z hashami, nie ponowną
weryfikacją wszystkich 85 audytów.

## 1. Obiekt matematyczny

u(n)=n+68 Re((8+i)^n)+2 Re((4+i)*(-4+7i)^n).
Początek: 76,499,4134,37393,228720,1799543.
Wielomian charakterystyczny:
(T-1)^2*(T^2-16T+65)*(T^2+8T+65).
U=2-i, V=3+2i; A=UV, B=-U*conj(V).
Normy U,V,A,B: 5,13,65,65.
Dla n=2k, U^n=a+ib,V^n=c+id:
u(n)=2*(k+38ac+ad-bc-30bd).
Macierz biliniowa ma wyznacznik -1139=-17*67, rząd 2.

## 2. Najważniejszy odzyskany wynik: obie granice istnieją

- Dokładna dolna granica L=r+256M w ConcreteArchiveNative.lean,
  M=2^4096*3^2048*5^4096*7^2048*13^4096.
  L ~ 1.0641687782*10^11369, 11370 cyfr, 37768 bitów.
  2^37767 <= L. Certyfikat no_zero_below używa native_decide
  (compiler-trusted, 18 takich zależności), niezależnie odtworzony
  w Python/FLINT. Nie jest to dowód tylko ze standardowymi aksjomatami.
  Starsze 10^5474 oraz 10^5478 są nieaktualne.
- EffectiveABC, pierwszy pułap:
  2^(2^(3*2^32000000)), eta=1/10.
- Poprawiony: 2^(2^(3*2^27972050)), eta=143/1250,
  CI 49152908211, commit 19cd9859f12c367b69e45fb80dba8c8a4378136b.
- Najlepszy odzyskany ścisły wynik:
  Htight=heightThreshold(80/699)=2^(2^(3*2^27960000)).
  Twierdzenie hard_tight_upper:
  max(2147483648,Htight)<=n => hard n != 0.
  **Sprawdzono rzeczywisty stary log CI 49153795939: SUCCESS,
  hard_tight_upper zależy tylko od propext, Classical.choice,
  Quot.sound.** Commit 12a2864b7a24f3b72b633b1da84a1cc8b3df600c.
  Dowód z importowanym EffectiveABC, nie tylko arytmetyczny adapter.
  https://github.com/Proszeopomoc/doam-engine/actions/runs/49153795939
  Ostatni zapis UPPER_TIGHT.md mówił o oczekiwaniu na CI;
  ten zapis jest już nieaktualny. Rozwinięcie Htight to zapis
  symboliczny definicji, nie próba alokacji liczby.
- Nie sprawdzono przedziału L<=n<Htight. Optymalizacja eta
  jest blisko granicy tej konkretnej metody 0.1144493052.
  Samo dostrojenie eta nie zmniejszy wieży do skali L.

Źródła: CONCRETE_ARCHIVE.md, UPPER_TIGHT.md, OptimizedABC.lean,
UpperTightCore.lean, EFFECTIVE_ABC_ORBIT.md, STEP7_CLOSURE.md.

## 3. Arytmetyka 5,7,13: co jest dowodem, a co hipotezą

- Warunki konieczne: n=4 mod48, n=100 mod336, n=2164 mod3120,
  n=2 mod17; łącznie n=142564 mod371280. Dalsze bramki:
  j=(n-4)/48=435 mod1300, j=2 mod7, j=12 mod17.
- gamma7 to pełny pierwiastek 7-adyczny w zmiennej indeksu.
  gamma5,gamma13 to pierwiastki innych funkcji (części jednostkowe).
  Wymierna gamma7 jest równoważna istnieniu naturalnego zera;
  wykluczono wymierne niecałkowite i ujemne gałęzie. Główny
  GaloisTraceCandidate.lean: 183/183 PASS, CI 49347165598,
  commit 2d1366f037eb11aed22e537f2714d3720de97778 (status
  run ponownie sprawdzony).
- Przy zerze dokładne kontakty części jednostkowych:
  v5(n-gamma5)=n+1 i v13(n-gamma13)=n. To matematyczny
  argument z wcześniej zweryfikowanymi kontaktami norm;
  pełna analityczna identyfikacja nie jest w jednym twierdzeniu Lean.
  Dowody niewymierności gamma5,gamma13 w starszym audycie
  padic_irrationality nie rozstrzygają gamma7.
- Taylor, Newton, Strassmann, Hensel, CRT i Teichmuller:
  opis lokalny i dolna granica, nie globalne ograniczenie
  długości bloków zer. Zmiana podstawy 12/60 i wspólna
  precyzja nie utożsamiają pierwiastków.
- Dla dowolnego skończonego modułu m istnieją dowolnie duże
  indeksy z u(n)=0 mod m (argument matematyczny w
  LOCAL_GLOBAL_OBSTRUCTION.md; nie pełny audyt Lean).
  Żaden skończony iloczyn CRT sam nie wykluczy wszystkich zer.
- 263: fazy 1441 -> 4 -> 1 -> 0; formalnie 263^3 nie dzieli
  j przy zerze. Nie zakładać, że 263 jest jedynym wyjątkiem
  globalnie. Po rozszerzeniu do 10000 również 3659,5387
  mają cap 2. Pozostałe limity: 701 cap 0,525 cap 1.
- 997-smooth: 9/9 compiler-trusted PASS, CI 49368966448,
  potwierdzony status; połączone z dolną granicą.
  10000-smooth: dokładny replay + argument matematyczny,
  nie pełny Lean. Potencjalne zero wymaga p>10000 dzielącej j.
- Order <=10: obwiednia n <2^37376 sprzeczna z L;
  potencjalne zero wymaga pewnego p>997 z rzędem fazy >=11.
  Nie jest to ograniczenie wszystkich p. Mann 7/7, angular
  bridge 16/16, universal angular 7/7 strict PASS.
- Padé rzędu 1..4: kontakty 3,5,7,9; wysokości norm
  592,1708,3389,5634 bitów — wszystkie za duże.
  Krata wymierna na istniejących 2048 cyfrach: granica 3790 bitów,
  poniżej L. Lematy warunkowego końca 7/7 Lean PASS.

Źródła: CONCRETE_CLOSURE_TARGET.md, PROOF_STATUS.md,
TEICH_AUDIT.md, GLOBAL_ANGULAR_FERMAT.md, GLOBAL_PHASE_ORDER10.md,
PADE13_SEPARATION.md, CONTACT13_POLYNOMIAL_AUDIT.md.
Stare audyty: padic_relation_lattice, padic_taylor_newton,
mixed_newton_tail_word, padic_irrationality, joint_reflection.

## 4. Geometria: zachować wszystkie konstrukcje, nie powtarzać

- Wektor sześciowymiarowy, redukcje skalarne, okręgi jednostkowe,
  ruch kątowy, prędkości i przyspieszenia, operator odwrotny,
  przecięcia, stożki świetlne, Kepler, łuki, styczne, koła wpisane.
  Są dokładne reprezentacje, ale nie nowe niezależne warunki
  zerowania. Nierówność pierwszego styku nie wyklucza
  późniejszego przecięcia.
- Odwrócenie kierunku prędkości względnej 6.307967...% cyklu.
  2 miliony próbek nie wykazały zwiększenia szans na bliskie
  przecięcie; nie jest to dowód o wszystkich indeksach.
- Trójkąt, pole, normy 5/13, kwadraty i prostokąt:
  rzeczywisty wyróżnik jest kwadratem identycznie.
  13^n-5^n=6 mod7 nie jest kwadratem, ale ta różnica nie
  jest wymuszonym kwadratem naszego problemu.
- Ścisła redukcja do rodziny krzywych rodzaju 1, nie jednej
  stałej krzywej eliptycznej. Równania Pella nie rozwiązują
  wymogu zsynchronizowanych potęg.
- SimSkolem(6,2): wymaga drugiego niezależnego ciągu.
  Realne okręgi osobno i całe klasy modularne osobno nie dają
  niezależnego wiersza. Proste monomialne rozszerzenia
  mają wymiar d>=2s+4 i nie spełniają zbadanych kryteriów.
  10/10 Lean. Nie twierdzimy, że wszystkie nieliniowe
  redukcje są niemożliwe.
- Dwa ważone okręgi: styczność wykluczona modulo7
  (kwadrat 5 mod7); przy zerze tylko jeden punkt
  przecięcia może być całkowity. 16/16 Lean.
- Przeniesienie czynnika nad17 zachowuje normy, ale obrót
  konieczny do przywrócenia środka nie zachowuje całkowitości:
  -1 mod5 i +1 mod7 nie dają jednostki Gaussa. 12/12 Lean.
  Drugi punkt niecałkowity niezależnie od zera.
- Wspólny mianownik: odbicia z obu środków mają reszty
  1-i i 1+i mod7; nie można ich utożsamić. 5/5 Lean.
- NOWE: przy hipotetycznym zerze dokładne zredukowane
  mianowniki D=q13/17 i E=q5/17. D i E są osobno
  koprime z indeksem, nie zakładamy gcd(D,E)=1.
  Każda całkowita kombinacja A*X13+B*X5, B!=0,
  wymaga |B| >= (841/1521)*(13/5)^n.
  8/8 Lean lematu arytmetycznego, powiązanie z warunkami
  zera wykorzystuje starsze oddzielne audyty. Nie ma powodu,
  dla którego taka kombinacja miałaby być całkowita.
  Szczegóły JOINT_DENOMINATOR.md.

Źródła: VECTOR_ORBIT.md, EXPANDING_AXIS.md, FREEZE_ANALYSIS.md,
PROJECTIVE_SQUARE.md, TRIANGLE_MOD7_REVIEW.md, SECOND_ORBIT_ROW.md,
CIRCLE_CONTACT_POINT.md, CIRCLE_TRANSFER17.md,
COMMON_REFLECTION_POINT.md, JOINT_DENOMINATOR.md.
Starsze audyty: opposed_light_cones, kepler_normal_rotation,
joint_triangle_area, arc_lattice_cap, concave_two_arc_tangents,
auxiliary_incircle_norm, schur_genus_one, joint_norm_elimination,
joint_square_elimination, linear_resultant_factors.

## 5. Twierdzenia o wysokości i droga toriczna

- Dokładna powierzchnia P1 x P1, cztery rulings oraz
  G=(x+1)y+x+68, K+D=O(1,1). Wysokość
  h=n/2*log65+log68, kontakt obcięty <=log n.
  Geometria klasyczna, pełne kodowanie schematów Lean otwarte.
- Warunkowa nierówność Vojty: h/72<=log n+2+C.
  C<=2^37761 wystarczy przeciw L. Nie znamy rzeczywistej C.
  Nie przenosić liczbowego progu P1 na tę powierzchnię.
- Wykluczenie małych wielomianowych cięć: biliniowe 13/13,
  strip 6/6 Lean PASS. Dla dowolnego cięcia P o sumie stopni
  i logarytmie wysokości <=2^100, klasyczna redukcja
  resultant + Matveev wyklucza wspólne zero n>=2^1024.
  Audyt Lean 4/4 obejmuje budżety arytmetyczne, nie cały
  dowód wysokości/Matveev. Nie ma jeszcze prawidłowego cięcia.
- Symetryczny iloraz r=(x+y)/(xy+68), t=xy/(xy+68)^2.
  Na rzeczywistej orbicie r,t wymierne. Przy zerze r+1
  wykładniczo małe; t ma obwiednię wielomianową w n
  (Matveev). Gęstość torusa wyklucza stałą dodatnią separację,
  nie wyklucza separacji ilościowej. Cięcie w ilorazie
  można sprowadzić do jednowymiarowej granicy r=-1,
  z zachowaniem budżetu stopnia/wysokości.
- Prescribed cut C=-1: rzeczywisty toriczny input przygotowany,
  pełna obietnica Problem.Encoded nadal nieudowodniona.
  4 geometryczne proste nie są prawidłowym cięciem
  arytmetycznym; obowiązkowe punkty kontrolne to potwierdzają.
  Dawne interpolacje cięć obalone; domknięcie symetrii
  nie jest niezależnym holdoutem.
- Solver Vojta: lokalny etap build ukończony, właściwy probe
  niepowodzenie 15 XII 14:50:51Z, GMP Cannot allocate memory
  (size=4294572576). Nie ma zaakceptowanego cięcia.
  Kompaktowy checker 35/35 ścisłych lematów na rzeczywistym
  języku Herbrand, lecz testy syntetyczne, bez ekstrakcji
  właściwej teorii i pełnego dowodu. Nie wznawiać ciężkiego
  niekompaktowego procesu ani rozwoju silnika bez decyzji.

Źródła: TORIC_HEIGHT_TARGET.md, TORIC_SLOPE_RISK_AUDIT.md,
TORIC_RESULTANT_ESCAPE.md, TORIC_ANALYTIC_QUOTIENT.md,
TORIC_ANALYTIC_TRACE_BOUNDS.md, TORIC_QUOTIENT_BOUNDARY_ESCAPE.md,
TORIC_VOJTA_CONCRETE_INPUT.md, TORIC_VOJTA_RUNTIME_DIAGNOSTIC.md,
TORIC_COMPACT_BRIDGE.md. Lokalny status: D:/DOAM_VOJTA_BUILD/
local-native-status.json, toric-probe.check.log.

## 6. Jedno główne brakujące twierdzenie

Niech W=(34U^n+(4-i)*conj(U^n))*V^n, S13=n+conj(W).
N(S13)=n*u(n)+13^n*q13. Dla n=4+48j, j>=1,
|n*u(n)|<13^n i norma jest niezerowa.
Ścisły hard_nonzero_iff_discrete_contact13:
  forall n, hard n != 0
  iff forall j>=1,
    padicValInt 13 (norm (contactS13 (2+24*j))) < 4+48*j.
To NIE jest udowodniona nierówność; to udowodniona równoważność.
Alternatywne cele: niewymierność pełnej gamma7,
ilościowa separacja dwóch orbit, poprawne małe cięcie Vojty
lub nowy pułap <2^37767. Dowód ograniczający prime support
również może zamknąć problem po połączeniu z certyfikatami.

## 7. Decyzja o dalszych pracach

Trzymać się jednego ciągu i wcześniej ustalonego celu.
Nowa konstrukcja musi używać rzeczywistego założenia u(n)=0
i dawać NIEZALEŻNĄ informację, nie kolejne równoważne równanie.
Ustalony pułap Htight istnieje; nie zwiększać skończonych tabel
jako substytutu dowodu. Preferować nową nierówność arytmetyczną
na kontakcie lub zastosowanie właściwego twierdzenia o wysokości
z jawnym małym budżetem. Nie wznawiać silnika.
Główny audyt 183/183 bez zmian. Najnowsze osobne moduły
Padé, drugi wiersz, styczność, transfer17, wspólny punkt,
mianowniki mają odpowiednio 7,10,16,12,5,8 raportów strict PASS.
Nie sumować ich z Galois jako jednego end-to-end dowodu.

Zapis na właścicielskim PC DESKTOP-688UDEC i GitHubie,
gałąź research/global-separation. GitHub Actions wyłączone;
odczyt historycznych logów nie uruchamia nowych obliczeń.
Nie modyfikowano pozostałych repozytoriów ani starych plików.
