# Drugi ciąg rzędu 6. Decyzja z 17 grudnia 2026

Cel to bezwarunkowo ustalić, czy istnieje naturalne n z hard n = 0. Uogólnienia odkładamy.

## Droga 1 — binarna, wybrana do pierwszej próby
BinaryOrbit.lean definiuje D(k)=4·2^k i r(k)=digit k. Jest to cała reszta.
Zaczynamy od r(0)=0. Dwie potęgi Gaussa wyznaczają następną resztę.
Według iff_stop zero w n jest równoważne trwałemu zatrzymaniu na n.

BinaryStep.lean dowodzi, że dla t>0 wartości od r(k) do r(k+t) są równe
dokładnie wtedy, gdy D(k+t) dzieli hard(r(k)). W szczególności hard(20)
daje 512 modulo 1024. Dlatego wartość 20 utrzymuje się od kroku 3 do 7
i zmienia się w kroku 8 na 532 (BinaryOrbit.pause).

Otwarte pozostaje wykazanie, że dla dowolnie późnych k podzielność przez
D(k+1) zawodzi. Samo kryterium ani skończona seria zmian tego nie dowodzą.
W dalszej pracy należy szukać ograniczenia długości przerwy bez założenia,
że hard(r(k)) jest niezerowe. Takie założenie byłoby błędnym kołem.

## Droga 2 — rezerwowa, przez górną granicę
HardCutoff.lean redukuje przedział n < D(k) do jednego kandydata r(k).
Potrzebna jest udowodniona granica obejmująca wszystkie ewentualne zera
i wykluczenie kandydata. Do tej pory nie uzyskaliśmy takiej granicy.

## Odtworzenie
Lean 4.34.1, PowerShell w tym katalogu z lean na PATH.
    $env:LEAN_PATH=(Get-Location).Path
    lean -o ZeroPhase.olean ZeroPhase.lean
    lean -o OrbitFormula.olean OrbitFormula.lean
    lean -o BinaryOrbit.olean BinaryOrbit.lean
    lean BinaryStep.lean
    lean HardCutoff.lean
Wyniki audytu nowych twierdzeń są w BinaryStep.check.txt.
## Droga 1 — próg trwałego zatrzymania
BinaryDeadline.lean. Dla wartości r=digit k wystarczy sprawdzić stałość
od kroku k do B=max(k+1,4r+5) włącznie. Jest ona równoważna hard r=0
oraz stałości na zawsze od k. Dowód korzysta z |hard r| < 80·16^r
oraz D(4r+5)=128·16^r. Gdy r mod 48 jest różne od 4, zmiana nastąpi
najpóźniej w kroku B. Krok 8 pokazuje, że test modulo 48 nie zawsze
rozstrzyga. B zależy od k i r. Nie jest globalną granicą indeksu zera.
Otwarte: wykluczyć osiągnięcie tego progu dla każdego k.
Trzy główne twierdzenia nie zależą od native_decide. Dwa przykłady używają tej taktyki.
Po zbudowaniu BinaryOrbit.olean w tym samym katalogu:
    lean -o BinaryStep.olean BinaryStep.lean
    lean BinaryDeadline.lean
## Droga 1 — skoki binarne i reszta modulo 3
BinaryJump.lean. Każda zmiana ma postać r(k+1)=r(k)+D(k).
Ponieważ 3 nie dzieli D(k), skok z reszty 1 modulo 3 wymusza
kolejny skok do kroku deadline(k+1) włącznie. Dla dowodu braku zer
wystarczy i jest konieczne wykazanie następnego skoku w tym terminie
po każdym skoku kończącym się na reszcie 1. To kryterium pozostaje otwarte.
Przykład 20 -> 532 -> 1556 pokazuje wejście w tę klasę i wyjście z niej.
Przykład używa native_decide, główne twierdzenia go nie używają.
Po zbudowaniu BinaryStep.olean:
    lean -o BinaryDeadline.olean BinaryDeadline.lean
    lean BinaryJump.lean
## Droga 1 — dodatkowy test potęg trójki
TernaryOrbit.lean. Przy T(j)=8·3^j obie potęgi Gaussa o wykładniku T(j)
są równe 1 modulo T(j+1). Dowód przez podnoszenie do sześcianu.
Od r(0)=4 wyliczamy r(j+1) przez F modulo T(j+1). Każde zero n spełnia
n mod T(j)=r(j). Niezgodność kandydata binarnego z dowolnym poziomem
wymusza kolejny skok do deadline(k). Wartość 532 przechodzi poziomy
3 i 9, odpada modulo 27. Przykłady używają native_decide.
Otwarte: istnienie niezgodności dla każdego potencjalnego zatrzymania.
Po zbudowaniu BinaryDeadline.olean:
    lean -o BinaryJump.olean BinaryJump.lean
    lean TernaryOrbit.lean
## Droga 1 — skończoność orbity przy ustalonym module
FiniteOrbit.lean. Przy T(j)=8·3^j istnieją powroty (TernaryOrbit.ret3),
ale dla 8+i nie ma jednego dodatniego wykładnika powrotu na wszystkich
poziomach. Dowód wykorzystuje wzrost normy kwadratowej potęgi.
Dla konkretnego n mamy hard n=0 wtedy i tylko wtedy, gdy r(4n+6)=n,
gdzie r jest pełną resztą trójkową modulo T, a nie cyfrą binarną.
Wynika to z ograniczenia wartości, zgodności sąsiednich poziomów
i równania rekurencji. To test dla zadanego n, bez gwarancji przyspieszenia.
Nie wyklucza wszystkich n. Po zbudowaniu BinaryJump.olean:
    lean -o TernaryOrbit.olean TernaryOrbit.lean
    lean FiniteOrbit.lean
## Audyt powtórzeń — punkt stały
Wcześniejsza próba 63e6a95. W GaloisTraceCandidate.lean sprawdzono
hard_T_contracting, hard_zero_iff_fixed i hard_unique_zero_irrational_iff
(wiersze 2723–2776). Ostatnie twierdzenie przy założeniach o ciele i zerze
hardMahlerF daje równoważność niewymierności parametru t7 z brakiem
naturalnego zera hard. Indeks gamma7=4+48*t7 ma tę samą wymierność.
Log na PC D:/DOAM_VOJTA_BUILD/oco-contact-GaloisTraceCandidate.check.log
podaje dla tej równoważności propext, Classical.choice, Quot.sound.
PROOF_STATUS.md rozróżnia pełną interpolację dla 7 od części jednostkowych
dla 5 i 13. OCO_RESEARCH_SYNTHESIS.md opisuje obserwację addytywną.
BinaryOrbit.iff_stop i BinaryJump.coherent realizują pokrewną redukcję
binarną. Ponowne dowodzenie istnienia lub jednoznaczności punktu
stałego nie rozstrzyga naturalności. Brak dowodu niewymierności t7.
## Droga 1 — wspólna rekurencja dla 2, 3 i 7
Joint42.lean, moduł M(k)=48·42^k. r(0)=4, r(k+1)=F(M(k+1),r(k)).
W każdym kroku wzrasta o jeden wykładnik każdego z trzech czynników.
Konstrukcja działa bez utożsamiania elementów różnych ciał p-adycznych.
Obie podstawy do potęgi M(k) wracają do jedynki modulo M(k+1).
Dla każdego naturalnego n zachodzi hard n=0 wtedy i tylko wtedy,
gdy r(n+1)=n. Brak zer jest równoważny warunkowi k ≤ r(k) dla każdego k.
Nierówność pozostaje otwarta. Sama zmiana zapisu nie gwarantuje szybszych obliczeń.
Pierwsza pauza 37→38 kończy się zmianą 38→39. Sprawdzenie poziomu 200
daje niezależną dolną granicę 2^1024, słabszą od wyników archiwalnych.
Tylko dwa testy liczbowe używają native_decide. Główne równoważności
używają standardowych aksjomatów Lean. Po zbudowaniu TernaryOrbit.olean:
    lean Joint42.lean
## Wspólna rekurencja — skoki i próg dla konkretnego indeksu
JointGrowth.lean. Przy zmianie r(k+1)=r(k)+d M(k), 1 ≤ d ≤ 41.
Monotoniczność gwarantuje j ≤ r(j) od k+1 do r(k)+M(k) włącznie.
Blok 14 potęg obu podstaw daje ograniczenie współrzędnych przez
czynnik 42^8. Dla C(n)=10+8 floor(n/14) mamy |hard n| < M(C(n))
oraz n < M(C(n)). Dowód early daje hard n=0 wtedy i tylko wtedy,
gdy r(C(n)+1)=n. Można wybrać wcześniejszy z tego i starego testu n+1.
Dla n=1108 daje to 643 zamiast 1109. Liczba poziomów nie jest pomiarem czasu.
growth_iff: brak zer równoważny k ≤ C(r(k)) dla wszystkich k.
Nie dowiedziono tej nierówności globalnie. Nadal trzeba wykluczyć przerwę,
która osiągnie próg. Po zbudowaniu TernaryOrbit.olean:
    lean -o Joint42.olean Joint42.lean
    lean JointGrowth.lean
## Wspólna rekurencja i test 65, 107
Lean wykazuje, że skok zmienia resztę modulo 65, gdyż M(k) jest
względnie pierwsze z 65 i mnożnik skoku należy do zakresu 1..41.
Jeżeli r(k) nie spełnia któregoś warunku n%65=19, n%107=73,
następny skok nastąpi na przejściu j do j+1 przy
k <= j <= max(k,cut(r(k))). first240 sprawdza k od 0 do 240 włącznie.
Osobna kontrola skoków w joint_gate_scan.py. Wykluczenie dla wszystkich
późniejszych kandydatów spełniających oba warunki pozostaje otwarte.
Po zbudowaniu JointGrowth.olean:
    lean -o JointPause.olean JointPause.lean
    lean JointGate.lean