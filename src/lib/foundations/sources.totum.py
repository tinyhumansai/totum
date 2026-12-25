"""Named publications used for measurements.

Each key names the publication or dataset used to choose a value. Distinct cited editions have
distinct keys. Row, table, and equation details belong with the measurements. Entries for
illustrative readings identify the examples that supply those numbers.
"""

codata_2022 = source("nist-codata-2022")

source(
    "benzekry-2014-breast-growth",
    "Benzekry et al., Classical Mathematical Models for Description and Prediction "
    "of Experimental Tumor Growth",
    doi="10.1371/journal.pcbi.1003800",
    year=2014,
)

source(
    "franchini-2015-growth",
    "Franchini, Ihssen and Egli, Effect of Global Regulators RpoS and Cyclic-AMP/CRP",
    url="https://doi.org/10.1371/journal.pone.0133793",
    year=2015,
)
source(
    "ensdf",
    "Evaluated Nuclear Structure Data File, level energies, via the IAEA Live Chart of Nuclides",
    url="https://nds.iaea.org/relnsd/vcharthtml/VChartHTML.html",
)

source(
    "esquerre-2014-growth",
    "Esquerré et al., Dual role of transcription and transcript stability in E. coli",
    url="https://doi.org/10.1093/nar/gkt1150",
    year=2014,
)
source(
    "folsom-carlson-2015-carbon",
    "Folsom and Carlson, Physiological, biomass elemental composition and proteomic analyses "
    "of E. coli",
    url="https://doi.org/10.1099/mic.0.000118",
    year=2015,
)
source(
    "katori-2003",
    "Katori, Takamoto, Pal'chikov and Ovsiannikov, Ultrastable Optical Clock with Neutral Atoms "
    "in an Engineered Light Shift Trap",
    doi="10.1103/physrevlett.91.173005",
    year=2003,
)

source(
    "ludlow-2015",
    "Ludlow, Boyd, Ye, Peik and Schmidt, Optical atomic clocks, Reviews of Modern Physics 87, 637",
    doi="10.1103/revmodphys.87.637",
    year=2015,
)

source(
    "porsev-2006",
    "Porsev and Derevianko, Multipolar theory of black-body radiation shift of atomic energy "
    "levels and its implications for optical lattice clocks, Physical Review A 74, 020502",
    doi="10.1103/physreva.74.020502",
    year=2006,
)

source(
    "sauer-1999-growth",
    "Sauer et al., Metabolic flux ratio analysis of E. coli central carbon metabolism",
    url="https://doi.org/10.1128/JB.181.21.6679-6688.1999",
    year=1999,
)

hau_1998_sodium_images = source(
    "hau-1998-sodium-images",
    "Hau et al., Near-resonant spatial images of confined Bose-Einstein condensates "
    "in a 4-Dee magnetic bottle",
    year=1998,
    doi="10.1103/PhysRevA.58.R54",
)


planck_2018_i = source(
    "planck-2018-i",
    "Planck 2018 results I",
    year=2020,
    doi="10.1051/0004-6361/201833880",
)

planck_2018_vi = source(
    "planck-2018-vi",
    "Planck 2018 results VI",
    year=2020,
    doi="10.1051/0004-6361/201833910",
)

source(
    "planck-2018-x",
    "Planck 2018 results X, Constraints on inflation, arXiv:1807.06211",
    year=2020,
    doi="10.1051/0004-6361/201833887",
)

ame_2020 = source(
    "ame-2020",
    "Atomic mass evaluation",
    edition="AME2020",
    year=2021,
    doi="10.1088/1674-1137/abddaf",
)

nubase_2020 = source(
    "nubase-2020",
    "NUBASE nuclear data evaluation",
    edition="NUBASE2020",
    year=2021,
    doi="10.1088/1674-1137/abddae",
)

source(
    "raman-2001-be2",
    "Raman, Nestor and Tikkanen, Transition probability from the ground to the first-excited 2+"
    " state of even-even nuclides, Table I",
    year=2001,
    doi="10.1006/adnd.2001.0858",
)


source(
    "3b-helmholtz-d1000644",
    "3B Scientific Helmholtz coils D 1000644",
    url="https://3bscientific.com/cm/helmholtz-coils-d-1000644-u191051-3b-scientific-teltron,p_661_9634.html",
)

source("abbott-2016", "Abbott et al., PRL 116, 241102", year=2016)

source(
    "abbott-2018-gw170817",
    "LIGO and Virgo, GW170817: measurements of neutron star radii and equation of state, PRL 121,"
    " 161101 (2018), arXiv:1805.11581: Lambda of 1.4 suns 190 +390 -120 at 90%",
    year=2018,
    doi="10.1103/PhysRevLett.121.161101",
)
source(
    "abbott-2016-ringdown",
    "Abbott et al., PRL 116, 221101",
    year=2016,
    doi="10.1103/PhysRevLett.116.221101",
)

source("adelberger-2011", "Adelberger et al., Rev. Mod. Phys. 83, 195", year=2011)

source(
    "agrait-2003",
    "Agrait, Levy Yeyati and van Ruitenbeek, Quantum properties of atomic-sized conductors, "
    "Phys. Rep. 377, 81 (2003), arXiv:cond-mat/0208239",
    doi="10.1016/S0370-1573(02)00633-6",
    year=2003,
)

source(
    "adhikari-2021-prex-2",
    "PREX Collaboration, Adhikari et al., Accurate determination of the neutron skin thickness of"
    " 208Pb through parity-violation in electron scattering, PRL 126, 172502 (2021),"
    " arXiv:2102.10767: Rn - Rp = 0.283 +- 0.071 fm",
    year=2021,
    doi="10.1103/PhysRevLett.126.172502",
)
source(
    "adhikari-2022-crex",
    "CREX Collaboration, Adhikari et al., Precision determination of the neutral weak form factor"
    " of 48Ca, PRL 129, 042501 (2022), arXiv:2205.11593: Rn - Rp = 0.121 +- 0.026 (exp) +- 0.024"
    " (model) fm",
    year=2022,
    doi="10.1103/PhysRevLett.129.042501",
)

source("al-ramadhan-gidley-1994", "Al-Ramadhan and Gidley, PRL 72, 1632", year=1994)

source(
    "agiotis-2021",
    "Agiotis and Meunier, Optical power limiter in the femtosecond filamentation regime, Sci. "
    "Rep. 11, 14270 (2021), Table 1",
    doi="10.1038/s41598-021-93683-x",
    year=2021,
)

source(
    "anderson-1995",
    "Anderson et al., Science 269, 198",
    year=1995,
    url="https://homepages.physik.uni-muenchen.de/~vondelft/Lehre/09qm/lec15-16-BoseEinsteinCondensation/Anderson1995.pdf",
)

source(
    "angell-1997",
    "C. A. Angell, J. Res. Natl. Inst. Stand. Technol. 102, 171",
    year=1997,
)

source("aoyama-2018", "Aoyama et al. 2018", year=2018)

source(
    "aragon-hahn-2006-protein-transport",
    "Aragon and Hahn, Precise Boundary Element Computation of Protein Transport Properties",
    edition="Biophysical Journal 91, 1591, Tables 2 and 3",
    year=2006,
    doi="10.1529/biophysj.105.078188",
)

source(
    "erickson-2009-hemoglobin-sedimentation",
    "Erickson, Size and Shape of Protein Molecules at the Nanometer Level",
    edition="Biological Procedures Online 11, 32, Table 4",
    year=2009,
    doi="10.1007/s12575-009-9008-x",
)

source(
    "chin-2010",
    "Chin, Grimm, Julienne and Tiesinga, Feshbach resonances in ultracold gases, Rev. Mod. Phys. "
    "82, 1225 (2010), arXiv:0812.1496",
    doi="10.1103/RevModPhys.82.1225",
    year=2010,
)

source(
    "colvin-1952-lysozyme-transport-quoted",
    "Colvin's lysozyme transport coefficients as reproduced in Physical Chemistry of Food Process",
    edition="Vol. 2, Table 7-3",
    url="https://dokumen.pub/physical-chemistry-of-food-process-vol-2-first-edition.html",
)

source(
    "colvin-1952-lysozyme-volume-quoted",
    "Colvin's lysozyme specific volume as quoted by Sophianopoulos et al.",
    edition="Journal of Biological Chemistry 237, 1109",
    year=1962,
    doi="10.1016/S0021-9258(18)60292-3",
)

source(
    "bouchy-carrier-2002",
    "Bouchy and Carrier, The acoustic spectrum of alpha Cen A, A&A 390, 205 (2002), "
    "arXiv:astro-ph/0206051",
    year=2002,
    url="https://arxiv.org/abs/astro-ph/0206051",
)

source(
    "brulle-schneider-stimming-2012",
    "Brülle, Schneider and Stimming, Fundamental Investigation of the HER on a Pt(111) Surface",
    edition="Zeitschrift für Physikalische Chemie 226, 919, Figure 2",
    year=2012,
    doi="10.1524/zpch.2012.0249",
)

source(
    "goldsmith-2012",
    "Goldsmith, Langer, Pineda and Velusamy, Collisional excitation of the [C II] fine structure "
    "transition in interstellar clouds, Astrophys. J. Suppl. 203, 13 (2012), arXiv:1209.4536",
    doi="10.1088/0067-0049/203/1/13",
    year=2012,
)

source(
    "hoth-2023-nist-f3",
    "Hoth et al., NIST-F3, a Cesium Fountain Frequency Reference",
    edition="PTTI, section II",
    year=2023,
    doi="10.33012/2023.18691",
)

source("armen-2007", "G. B. Armen, Hall Effect Experiment, Univ. of Tennessee, 2007", year=2007)

source(
    "asai-2008",
    "Asai et al., arXiv:0805.4672",
    year=2008,
    url="https://arxiv.org/abs/0805.4672",
)

source("atct-1-228", "Active Thermochemical Tables", edition="1.228", url="https://atct.anl.gov/")

source(
    "babenko-petrov-0704-1024",
    "Babenko and Petrov, arXiv:0704.1024",
    url="https://arxiv.org/abs/0704.1024",
)

source(
    "balasubramanian-2014",
    "Balasubramanian et al., Sci. Rep. 4, 6265 (2014): aligned HfCo7 nanoparticles at 300 K",
    year=2014,
)

source(
    "bansal-doremus-1986",
    "N. P. Bansal and R. H. Doremus, Handbook of Glass Properties (Academic Press, 1986)",
    year=1986,
)

source("barozzi-2017", "Barozzi", year=2017)

source("barrett-1956", "Barrett, Acta Crystallogr. 9, 671", year=1956)

source(
    "basu-antia-2008",
    "Basu and Antia, Phys. Rep. 457, 217 (2008), arXiv:0711.4590",
    year=2008,
    url="https://arxiv.org/abs/0711.4590",
)

source("bauld-isobutane", "Bauld, UT Austin, statistics.htm: chlorination of isobutane")

source(
    "ben-dor-2002-shock-reflection",
    "Ben-Dor et al., Prog. Aerosp. Sci. 38, 347-387",
    year=2002,
    doi="10.1016/S0376-0421(02)00009-X",
)

source("benedict-2007", "Benedict and others, AJ 133, 1810", year=2007)

source(
    "bennett-2006",
    "Bennett et al. (Muon g-2), Phys. Rev. D 73, 072003 (2006), arXiv:hep-ex/0602035",
    year=2006,
    url="https://arxiv.org/abs/hep-ex/0602035",
)

source(
    "benson-1970",
    "Benson, NSRDS-NBS 21",
    year=1970,
    url="https://nvlpubs.nist.gov/nistpubs/Legacy/NSRDS/nbsnsrds21.pdf",
)

source("berkeley-hartley-1916", "Berkeley and Hartley 1916", year=1916)

source("bezginov-2019", "Bezginov et al., Science 365, 1007", year=2019)

source("bohlin-savage-drake-1978", "Bohlin, Savage and Drake, ApJ 224, 132", year=1978)

source("bolton-2008", "Bolton et al. 2008, ApJ 682, 964", year=2008)

source(
    "bommarito-peyret-santalucia-2000",
    "Bommarito, Peyret, and SantaLucia 2000, NAR 28:1929",
    year=2000,
)

source("bond-2017", "Bond et al., ApJ 840, 70", year=2017)

source(
    "bond-bergeron-bedard-2017",
    "Bond, Bergeron, and Bedard, ApJ 848, 16 (2017); Mason et al.",
    year=2017,
)

source("borexino-2018", "Borexino, Nature 562, 505", year=2018)

source("borexino-2019", "Borexino", year=2019)

source(
    "bosch-hale",
    "Bosch-Hale reactivity fit, as reproduced in UWFDM-1268",
    url="https://fti.neep.wisc.edu/fti.neep.wisc.edu/pdf/fdm1268.pdf",
)

source("brown-moritani-okamoto-1956", "Brown, Moritani, Okamoto 1956", year=1956)

source("buck-2002", "IUPAC 2002, Buck et al.", year=2002)

source(
    "butera-comi-0006009",
    "Butera and Comi, arXiv:hep-lat/0006009, series for chi, in v = tanh(J/kT)",
    url="https://arxiv.org/abs/hep-lat/0006009",
)

source(
    "buxton-1988",
    "Buxton et al., J. Phys. Chem. Ref. Data 17, 513",
    year=1988,
    url="https://srd.nist.gov/jpcrdreprint/1.555805.pdf",
)

source(
    "carbonic-anhydrase-pmc4353399",
    "Boone et al., Structural, catalytic and stabilizing consequences of aromatic cluster "
    "variants in human carbonic anhydrase II",
    year=2013,
    doi="10.1016/j.abb.2013.09.001",
)

source(
    "cellino-2015",
    "Cellino et al. 2015, arXiv:1506.00554",
    year=2015,
    url="https://arxiv.org/abs/1506.00554",
)

source("ceperley-alder-1980", "Ceperley and Alder, Phys. Rev. Lett. 45, 566", year=1980)

source(
    "chang-bestul-1972",
    "S. S. Chang and A. B. Bestul, J. Chem. Phys. 56, 503",
    year=1972,
)

source(
    "chen-guo-hao-2013",
    "Chen, Guo and Hao, Applied Optics 52, 3655, Table 1",
    year=2013,
    url="https://opg.optica.org/ao/abstract.cfm?uri=ao-52-16-3655",
)

source(
    "chirikov-shepelyansky-2008",
    "B. V. Chirikov and D. L. Shepelyansky, Chirikov standard map, Scholarpedia 3, 3550 (2008), "
    "the golden curve breaks at K = 0.971635...",
    year=2008,
    doi="10.4249/scholarpedia.3550",
)

source("choudhury-2024", "Choudhury et al., ApJL 971, L20", year=2024)

source("clemence-1947", "Clemence, Rev. Mod. Phys. 19, 361", year=1947)

source(
    "clisby-2010",
    "N. Clisby, Phys. Rev. Lett. 104, 055702 (2010), Monte Carlo on the cubic lattice",
    year=2010,
)

source(
    "clisby-mccoy-2006",
    "N. Clisby and B. M. McCoy, J. Stat. Phys. 122, 15 (2006), table 1, hard spheres in three "
    "dimensions, arXiv:cond-mat/0503525",
    year=2006,
    doi="10.1007/s10955-005-8080-0",
)

source(
    "codata-key-values-1989",
    "Cox, Wagman and Medvedev, CODATA Key Values for Thermodynamics",
    year=1989,
)

source("coey-2001", "Coey, Lecture Notes in Physics 569 (2001), pp. 277-297", year=2001)

source("colless-dunn-1996", "Colless and Dunn 1996, ApJ 458, 435", year=1996)

source("cooke-pettini-steidel-2018", "Cooke, Pettini, and Steidel, ApJ 855, 102", year=2018)

source(
    "corruccini-gniewek-1960",
    "Specific Heats and Enthalpies of Technical Solids at Low Temperatures",
    edition="NBS Monograph 21",
    year=1960,
    doi="10.6028/NBS.MONO.21",
)

source(
    "corruccini-gniewek-1961",
    "Thermal Expansion of Technical Solids at Low Temperatures",
    edition="NBS Monograph 29",
    year=1961,
    url="https://nvlpubs.nist.gov/nistpubs/Legacy/MONO/nbsmonograph29.pdf",
)

source("crc-handbook", "CRC Handbook of Chemistry and Physics")

source("crc-handbook-93", "CRC Handbook of Chemistry and Physics", edition="93rd")

source(
    "crc-magnetic-susceptibility",
    "CRC Handbook, Magnetic Susceptibility of the Elements and Inorganic Compounds",
    url="https://www.fizika.si/magnetism/MagSusceptibilities.pdf",
)

source("danielewicz-lee-2014", "Danielewicz and Lee, Nucl. Phys. A 922, 1", year=2014)

source("del-burgo-allende-prieto-2016", "del Burgo and Allende Prieto", year=2016)

source("deming-2005", "Deming et al., Nature 434, 740", year=2005)

source(
    "deming-deming-1935",
    "Some Physical Properties of Compressed Gases. V. The Joule-Thomson Coefficient for Nitrogen",
    year=1935,
    doi="10.1103/PhysRev.48.448",
)

source(
    "deng-blote-2003",
    "Deng and Blote, 2003, as listed in table X of arXiv:1806.03558",
    year=2003,
    url="https://arxiv.org/abs/1806.03558",
)

source(
    "dickey-1994",
    "Dickey et al., Science 265, 482 (1994), as quoted in arXiv:0908.0249",
    year=1994,
    url="https://arxiv.org/abs/0908.0249",
)

source(
    "dollfus-bowell-1971",
    "Dollfus and Bowell, Astronomy & Astrophysics 10, 29, Table 4",
    year=1971,
    url="https://articles.adsabs.harvard.edu/pdf/1971A%26A....10...29D#page=15",
)

source("dresselhaus-1955", "Dresselhaus, Kip and Kittel, Phys. Rev. 98, 368", year=1955)

source(
    "durdaut-2006-08515",
    "Durdaut, Wolframm and Hoft, arXiv:2006.08515",
    url="https://arxiv.org/abs/2006.08515",
)

source("dyke-mack-muenter-1977", "Dyke, Mack, and Muenter 1977", year=1977)

source("eht-m87-2019", "Event Horizon Telescope, ApJL 875, L1", year=2019)

source("eht-sgra-2022", "Event Horizon Telescope, ApJL 930, L12", year=2022)

source(
    "enzo-bml-uw8555",
    "Enzo Life Sciences, data sheet of BML-UW8555, bovine ubiquitin, electrospray",
)

source(
    "epcos-siferrit-2001",
    "EPCOS SIFERRIT materials data book (08/01), material properties of N 27",
    year=2001,
)

source("equilibrator-3", "eQuilibrator", edition="3", url="https://equilibrator.weizmann.ac.il")

source(
    "eriksen-2020",
    "Eriksen et al., Phys. Rev. C 102, 024320 (2020), arXiv:2007.15374",
    year=2020,
    url="https://arxiv.org/abs/2007.15374",
)

source("everitt-2011", "Everitt et al., PRL 106, 221101", year=2011)

source("fan-2023", "Fan et al., PRL 130, 071801", year=2023)

source("fernandez-1997", "Fernandez et al. 1997", year=1997)

source(
    "ferrenberg-xu-landau-2018",
    "Ferrenberg, Xu and Landau, Phys. Rev. E 97, 043301 (2018), arXiv:1806.03558",
    year=2018,
    url="https://arxiv.org/abs/1806.03558",
)

source(
    "ferroxcube-p18-11",
    "Ferroxcube data sheet P18/11, core sets for filter applications (2008 Sep 01)",
)

source(
    "ferroxcube-p22-13-i",
    "Ferroxcube data sheet P22/13/I, core sets for general purpose transformers (2008 Sep 01)",
)

source(
    "fetter-1203-3183",
    "Fetter, arXiv:1203.3183, roton minimum and sound of superfluid helium 4",
    url="https://arxiv.org/abs/1203.3183",
)

source(
    "firdaouss-guermond-le-quere-1997",
    "Firdaouss, Guermond and Le Quere, J. Fluid Mech. 343, 331",
    year=1997,
)

source(
    "fixsen-1996",
    "Fixsen et al., ApJ 473, 576 (1996), arXiv:astro-ph/9605054",
    year=1996,
    url="https://arxiv.org/abs/astro-ph/9605054",
)

source("fixsen-2009", "Fixsen, ApJ 707, 916", year=2009)

source("flag-2021", "FLAG 2021", year=2021)

source("flory-1971", "P. J. Flory, Pure Appl. Chem. 26, 309", year=1971)

source(
    "fojcik-2025",
    "Fojcik et al., Molecules 30, 4406",
    year=2025,
    url="https://pmc.ncbi.nlm.nih.gov/articles/PMC12654972/",
)

source("fonseca-2021", "Fonseca et al., ApJL 915, L12", year=2021)

source("fulmer-2010", "Fulmer et al.", year=2010)

source("gaia-dr3", "Gaia Data Release 3", edition="DR3", url="https://gea.esac.esa.int/archive/")

source("garg-colo-2018", "Garg and Colo, Prog. Part. Nucl. Phys. 101, 55", year=2018)

source(
    "glass-beads-1103-4338",
    "arXiv:1103.4338 (glass beads 0.5, 1 and 2 mm in water), text and Fig. 3",
    url="https://arxiv.org/abs/1103.4338",
)

source(
    "glass-microspheres-1202-3818",
    "arXiv:1202.3818 (soda lime glass microspheres, 42 um)",
    url="https://arxiv.org/abs/1202.3818",
)

source(
    "go-2010",
    "Go et al., Role of Lys-12 in catalysis by triosephosphate isomerase",
    year=2010,
    doi="10.1021/bi100538b",
)

source(
    "google-quantum-ai-2023",
    "Google Quantum AI, Nature 614, 676 (2023), arXiv:2207.06431",
    year=2023,
    url="https://arxiv.org/abs/2207.06431",
)

source(
    "goldsmith-mason-1962",
    "Goldsmith and Mason, The flow of suspensions through tubes I, J. Colloid Sci. 17, 448-476",
    year=1962,
    url="https://www.scribd.com/document/741490563/1962-Goldsmith-Mason-The-flow-of-suspensions-through-tubes-I-single-spheres-rods-discs",
)

source(
    "google-quantum-ai-2024",
    "Google Quantum AI, arXiv:2408.13687",
    year=2024,
    url="https://arxiv.org/abs/2408.13687",
)

source(
    "graham-1846",
    "T. Graham (1846), On the Motion of Gases, Phil. Trans. 136, 573-631",
    year=1846,
    url="https://web.lemoyne.edu/Giunta/classicalcs/grahameff.html",
)

source(
    "grilli-di-cortona-2016",
    "Grilli di Cortona, Hardy, Pardo Vega and Villadoro, JHEP 2016(1), 034",
    year=2016,
    doi="10.1007/JHEP01(2016)034",
)

source(
    "marquet-geleyn-2013",
    "Marquet and Geleyn, Q. J. R. Meteorol. Soc. 139(670), 85-100, the constants of dry air and "
    "water vapour",
    year=2013,
    doi="10.1002/qj.1957",
)

source(
    "phelps-2015",
    "Phelps, Averett, Clark, Jones, Kelleher, Tobias and Yan, Rev. Sci. Instrum. 86, 073101, a "
    "sensitive Faraday rotation setup using triple modulation",
    year=2015,
    doi="10.1063/1.4923356",
)
source(
    "napoletano-2018",
    "Napoletano, Forte, Del Moro, Pietropaolo, Giovannelli and Berrilli, J. Space Weather Space "
    "Clim. 8, A11, a probabilistic approach to the drag-based model",
    year=2018,
    doi="10.1051/swsc/2018003",
)
source(
    "loparco-2013",
    "Loparco and Mazziotta, Astropart. Phys. 46, 77, a simple local interstellar spectrum model "
    "fitted to AMS and PAMELA proton fluxes",
    year=2013,
    doi="10.1016/j.astropartphys.2013.04.007",
)
source("gravity-2021", "GRAVITY Collaboration, A&A 647, A59", year=2021)

source(
    "bell-1978",
    "Bell, The acceleration of cosmic rays in shock fronts I, MNRAS 182, 147",
    doi="10.1093/mnras/182.2.147",
    year=1978,
)

source(
    "green-2019-snrs",
    "Green, A revised catalogue of 294 Galactic supernova remnants, JApA 40, 36 (VizieR VII/284)",
    doi="10.1007/s12036-019-9601-6",
    year=2019,
)

source(
    "bovy-2017",
    "Bovy, Galactic rotation in Gaia DR1, MNRAS 468, L63",
    doi="10.1093/mnrasl/slx027",
    year=2017,
)

source(
    "eilers-2019",
    "Eilers, Hogg, Rix and Ness, The Circular Velocity Curve of the Milky Way from 5 to 25 kpc, "
    "ApJ 871, 120",
    doi="10.3847/1538-4357/aaf648",
    year=2019,
)

source("green-1990", "Green, J. Appl. Phys. 67, 2944", year=1990, doi="10.1063/1.345414")

source("guver-ozel-2009", "Guver and Ozel, MNRAS 400, 2050 (2009), equation 1", year=2009)

source("hamer-wu-1972", "Hamer and Wu 1972", year=1972)

source(
    "han-jaffe-yoon-1997",
    "Han, Jaffe and Yoon, Macromolecules 30, 7425 (1997), small-angle neutron scattering",
    year=1997,
)

source(
    "hanneke-1009-4831",
    "Hanneke, Fogwell Hoogerheide and Gabrielse, arXiv:1009.4831",
    url="https://arxiv.org/abs/1009.4831",
)

source(
    "hayashi-2010",
    "Y. Hayashi, Earth Planets Space 62, 269-275",
    year=2010,
    doi="10.5047/eps.2009.11.006",
)

source("hensel-1965", "Hensel, Hasegawa and Nakayama, Phys. Rev. 138, A225", year=1965)

source(
    "herman-2304-14719",
    "Herman et al., via arXiv:2304.14719",
    url="https://arxiv.org/abs/2304.14719",
)

source("hocken-moldover-1976", "Hocken and Moldover, Phys. Rev. Lett. 37, 29", year=1976)

source("hooge-1981", "Hooge and Hoppenbrouwers (1969), in Hooge et al. (1981)", year=1969)

source(
    "ierardi-2014",
    "Ierardi et al., Nano-holes as standard leak elements, Measurement 58, 335-341",
    year=2014,
    url="https://www.sciencedirect.com/science/article/pii/S0263224114003972",
)

source(
    "housecroft-inorganic-chemistry",
    "Housecroft, Inorganic Chemistry, range of moments seen over compounds",
)

source(
    "huber-2011",
    "Huber et al., Testing scaling relations for solar-like oscillations from the main sequence "
    "to red giants using Kepler data, ApJ 743, 143 (2011), arXiv:1109.3460",
    year=2011,
    url="https://arxiv.org/abs/1109.3460",
)

source(
    "huber-herzberg-1979",
    "Huber and Herzberg, Constants of Diatomic Molecules (1979), via NIST Chemistry WebBook",
    year=1979,
    url="https://webbook.nist.gov/chemistry/",
)

source(
    "hughes-1935",
    "Hughes et al., J. Chem. Soc. 1935, 1525, via LON-CAPA (Newton, Chy 251)",
    year=1935,
)

source("iaea-nuclear-data-safeguards", "IAEA, Handbook of Nuclear Data for Safeguards")

source("iapws-r1-76-2014", "IAPWS R1-76(2014)", year=2014)

source(
    "igrf-13",
    "International Geomagnetic Reference Field",
    edition="13",
    url="https://www.ngdc.noaa.gov/IAGA/vmod/coeffs/igrf13coeffs.txt",
)

source("illustrative-dust", "Illustrative sight-line ratios for checking the dust extinction law")

source("illustrative-errors", "Illustrative readings for checking error bounds")

source("illustrative-fermat", "Illustrative uncertain distance for checking Fermat's principle")

source(
    "ioffe-gaas",
    "Ioffe Institute NSM Archive, GaAs band structure",
    url="https://www.ioffe.ru/SVA/NSM/Semicond/GaAs/bandstr.html",
)

source(
    "ioffe-germanium",
    "Ioffe Institute NSM Archive, Ge band structure",
    url="https://www.ioffe.ru/SVA/NSM/Semicond/Ge/bandstr.html",
)

source("ioffe-nsm", "Ioffe Institute NSM Archive", url="https://www.ioffe.ru/SVA/NSM/Semicond/")

source(
    "ioffe-silicon",
    "Ioffe Institute NSM Archive, Si band structure",
    url="https://www.ioffe.ru/SVA/NSM/Semicond/Si/bandstr.html",
)

source(
    "ising-universal-window",
    "Universal Window for Two Dimensional Critical Exponents, arXiv:0802.0480",
    url="https://arxiv.org/abs/0802.0480",
)

source("iso-tr-29922-2017", "ISO TR 29922:2017, as quoted on Wikipedia, Gas composition", year=2017)

source("iupac-atomic-weights", "IUPAC standard atomic weight of iron")

source(
    "janssen-2012",
    "Janssen et al., Metrologia 49 (2012) 294, arXiv:1202.2985",
    year=2012,
    url="https://arxiv.org/abs/1202.2985",
)

source(
    "jpl-catalogue-28001",
    "JPL catalogue 28001 (Winnewisser et al. 1997",
    year=1997,
    url="https://spec.jpl.nasa.gov/ftp/pub/catalog/c028001.cat",
)

source(
    "jun-2014",
    "Jun, Gavrilov and Bechhoefer, High-precision test of Landauer's principle in a feedback "
    "trap, Phys. Rev. Lett. 113, 190601 (2014), Table I, arXiv:1408.5089",
    doi="10.1103/PhysRevLett.113.190601",
    year=2014,
)

source(
    "keeffe-more-oferrall-2008",
    "Keeffe and More O'Ferrall, ARKIVOC 2008 (x) 183-204",
    year=2008,
)

source(
    "keilhacker-jet-p9836",
    "Keilhacker et al., JET-P(98)36",
    url="https://scipub.euro-fusion.org/wp-content/uploads/2014/11/JETP98036.pdf",
)

source(
    "kervella-2017",
    "Kervella et al., The radii and limb darkenings of alpha Centauri A and B, A&A 597, A137 "
    "(2017), Table 3, arXiv:1610.06185",
    year=2017,
    url="https://arxiv.org/abs/1610.06185",
)

source("kibedi-2020", "Kibedi et al., Phys. Rev. Lett. 125, 182701", year=2020)

source(
    "kiel-electrical-conductivity",
    "Kiel University, electrical conductivity",
    url="https://www.tf.uni-kiel.de/matwis/amat/mw2_ge/kap_2/backbone/r2_1_3.html",
)

source(
    "kittel-1976",
    "C. Kittel, Introduction to Solid State Physics, 5th ed. (1976)",
    edition="5th",
    year=1976,
    url="https://hyperphysics.gsu.edu/hbase/thermo/thercond.html",
)

source("kopp-lean-2011", "Kopp and Lean, GRL 38, 2011", year=2011, doi="10.1029/2010GL045777")

source(
    "kos-2016",
    "Kos, Poland, Simmons-Duffin and Vichi, JHEP 08 (2016) 036, arXiv:1603.04436",
    year=2016,
    url="https://arxiv.org/abs/1603.04436",
)

source("kratsis-hefter-may-2001", "Kratsis, Hefter, and May 2001", year=2001)

source(
    "ku-2012",
    "Ku, Sommer, Cheuk and Zwierlein, Revealing the superfluid lambda transition in the "
    "universal thermodynamics of a unitary Fermi gas, Science 335, 563 (2012), arXiv:1110.3309",
    doi="10.1126/science.1214987",
    year=2012,
)

source("lancashire-hydration", "Lancashire, UC Davis Chem 124A")

source(
    "koski-2014",
    "Koski, Maisi, Pekola and Averin, Experimental realization of a Szilard engine with a "
    "single electron, Proc. Natl. Acad. Sci. 111, 13786 (2014), arXiv:1402.5907",
    doi="10.1073/pnas.1406966111",
    year=2014,
)

source(
    "lecuyer-2015",
    "L'Ecuyer et al., J. Climate 28, 2015",
    year=2015,
    doi="10.1175/JCLI-D-14-00556.1",
)

source(
    "lee-kim-2610-00532",
    "Lee and Kim, arXiv 2610.00532",
    url="https://arxiv.org/abs/2610.00532",
)

source("lehman-2004", "Lehman et al., J. Res. NIST 109, 291", year=2004)

source(
    "libchaber-laroche-fauve-1982",
    "Libchaber, Laroche and Fauve, J. Physique Lett. 43 (1982) 211",
    year=1982,
    url="https://maths-people.anu.edu.au/~briand/NL2754_Davies_art.pdf",
)

source("libretexts-crystal-field", "Shriver, Atkins and Langford, via LibreTexts 5.6.04")

source("libretexts-pairing-energies", "LibreTexts 10.3.02, pairing energies")

source(
    "libretexts-permeability",
    "LibreTexts, Permeability of Some Common Materials (phys.libretexts.org, Messina)",
)

source(
    "libretexts-reusch-chlorination",
    "LibreTexts, Reusch, 13.5 Chlorination of Other Alkanes",
    url="https://chem.libretexts.org/Bookshelves/Organic_Chemistry/Map%3A_Organic_Chemistry_(Smith)/13%3A_Radical_Reactions/13.05%3A_Chlorination_of_Other_Alkanes",
)

source(
    "luo-bond-dissociation",
    "CRC Handbook, Bond Dissociation Energies (Luo): copy at wiki.ch.ic.ac.uk CCbonddiss.pdf",
)

source(
    "lyne-2015-crab",
    "Lyne et al., 45 years of rotation of the Crab pulsar",
    year=2015,
    doi="10.1093/mnras/stu2118",
)

source("machta-hughes-1970", "Machta and Hughes 1970, oxygen in dry air", year=1970)

source(
    "majumder-2309-06845",
    "Majumder et al., arXiv:2309.06845",
    url="https://arxiv.org/abs/2309.06845",
)

source(
    "march-7e",
    "March, Advanced Organic Chemistry, 7th ed., 10.G.i, schoolbag.info/chemistry/organic/88.html",
    edition="7th",
)

source(
    "margueron-2018",
    "Margueron, Hoffmann Casali, and Gulminelli, Phys. Rev. C 97, 025805",
    year=2018,
)

source(
    "mauger-1967",
    "E. Mauger, thesis, Bedford College",
    year=1967,
    url="https://repository.royalholloway.ac.uk/items/df9b24c2-c629-403f-bcad-9c2f07ea4eec/1",
)

source("mauro-2021", "Mauro, Kurkjian, Gupta and Kob, J. Am. Ceram. Soc. 104", year=2021)

source("mcgaugh-2012", "McGaugh 2012, AJ 143, 40", year=2012)

source(
    "mccluskey-stoker-2006",
    "McCluskey and Stoker, Raman observations of quantum interference in the nu1/2nu2 Fermi dyad"
    " region of carbon dioxide, arXiv:physics/0601182 (2006), section II.B and figure 1, quoting"
    " Howard-Lock and Stoicheff, J. Mol. Spectrosc. 37, 321 (1971)",
    year=2006,
    url="https://arxiv.org/abs/physics/0601182",
)

source(
    "miladinovic-2007",
    "Miladinovic, Ninkovic, Todorovic, and Rard, J. Solution Chem. 2007",
    year=2007,
)

source("millikan-1916", "Millikan, Phys. Rev. 7, 355", year=1916)

source(
    "mno-neutron-diffraction",
    "Magnetic properties and spin structure of MnO single crystal and powder, arXiv:1702.03879",
    url="https://arxiv.org/abs/1702.03879",
)

source("morel-2020", "Morel et al., Nature 588, 61", year=2020)

source("moser-1988", "Moser and others 1988, as quoted by himikatus.ru", year=1988)

source(
    "mukerjee-mysels-1971",
    "Mukerjee and Mysels, NSRDS-NBS 36 (1971), sodium alkyl sulfates at 25 C",
    year=1971,
)

source(
    "nasa-earth-fact-sheet",
    "NASA Earth Fact Sheet",
    url="https://nssdc.gsfc.nasa.gov/planetary/factsheet/earthfact.html",
)

source(
    "nasa-mercury-fact-sheet",
    "NASA Mercury Fact Sheet, Orbital Parameters",
    url="https://nssdc.gsfc.nasa.gov/planetary/factsheet/mercuryfact.html?level=1",
)

source(
    "nasa-moon-fact-sheet",
    "NASA Moon Fact Sheet (nssdc.gsfc.nasa.gov/planetary/factsheet/moonfact.html)",
)

source(
    "nasa-shape-drag",
    "NASA Glenn, Shape Effects on Drag: a sphere has a drag coefficient from .07 to .5",
)

source(
    "nasa-tm-x-2542",
    "NASA TM X-2542 (Behrendt and Hegland, 1972): iron sphere, 217.5(4) emu/g at 298.9 K",
    year=1972,
)

source(
    "neuman-organic-chemistry",
    "Neuman, Organic Chemistry, ch. 11, 11.3C and Fig. 11.16",
    url="https://chem.ucr.edu/media/2176/download",
)

source(
    "neutron-news-1992",
    "Neutron News 3, 29",
    year=1992,
    url="https://www.ncnr.nist.gov/resources/n-lengths/",
)

source(
    "nist-cccbdb-22",
    "NIST Computational Chemistry Comparison and Benchmark Database",
    edition="22",
    url="https://cccbdb.nist.gov/",
)

source(
    "nist-diatomic-spectra",
    "NIST Diatomic Spectral Database, 12C16O, H0, read in the archived copy of 2022 of",
    url="https://www.physics.nist.gov/PhysRefData/MolSpec/Diatomic/Html/Tables/CO.html",
)

source(
    "nist-janaf",
    "NIST-JANAF,  C-093, C-003, O-001, H-001, Cl-001, Cl-026",
    url="https://janaf.nist.gov/tables/",
)

source("nist-pb-sn", "NIST, Pb-Sn, calculated invariant")

source("nist-webbook", "NIST Chemistry WebBook, SRD 69", url="https://webbook.nist.gov/chemistry/")

source(
    "nist-webbook-fluids",
    "NIST Chemistry WebBook, thermophysical properties of fluid systems",
    url="https://webbook.nist.gov/chemistry/fluid/",
)

source(
    "noaa-geomagnetic-faq",
    'NOAA NCEI, : "Earth\'s magnetic field intensity is roughly between 25,000 - 65,000 nT"',
    url="https://www.ngdc.noaa.gov/geomag/faqgeom.shtml",
)

source(
    "nrl-plasma-formulary",
    "NRL Plasma Formulary, as tabulated in UWFDM-1268",
    url="https://fti.neep.wisc.edu/fti.neep.wisc.edu/pdf/fdm1268.pdf",
)

source(
    "nufit-6-0",
    "NuFIT 6.0, JHEP 12 (2024) 216, with Super-Kamiokande, normal ordering",
    edition="6.0",
    year=2024,
)

source(
    "oepen-kirschner-1989",
    "Oepen and Kirschner, Phys. Rev. Lett. 62, 819 (1989): 180 degree Bloch wall on Fe(100)",
    year=1989,
)

source(
    "openstax-chemistry-2e",
    "OpenStax, Chemistry 2e",
    edition="2e",
    url="https://openstax.org/details/books/chemistry-2e",
)

source(
    "openstax-organic-chemistry",
    "OpenStax, Organic Chemistry",
    url="https://openstax.org/details/books/organic-chemistry",
)

source("orosz-2014", "Orosz et al., ApJ 794, 154", year=2014)

source(
    "page-2003",
    "Page et al., ApJS 148, 233 (2003), arXiv:astro-ph/0302220",
    year=2003,
    url="https://arxiv.org/abs/astro-ph/0302220",
)

source(
    "pantheon-2018",
    "Pantheon: Scolnic and others, ApJ 859, 101 (2018), file lcparam_DS17f.txt",
    year=2018,
)

source(
    "pdg-2024",
    "Particle Data Group, Review of Particle Physics",
    edition="2024 review",
    year=2024,
    url="https://pdg.lbl.gov/2024/",
)

source(
    "pdg-2025",
    "Particle Data Group, Review of Particle Physics",
    edition="2025 update",
    year=2025,
    url="https://pdg.lbl.gov/2025/",
)

source("pietrzynski-2019", "Pietrzynski and others", year=2019)

source(
    "pollack-2009",
    "Pollack et al., Extreme tunability of interactions in a 7Li Bose-Einstein condensate, "
    "Phys. Rev. Lett. 102, 090402 (2009), arXiv:0811.4456",
    doi="10.1103/PhysRevLett.102.090402",
    year=2009,
)

source(
    "puchalski-2308-04907",
    "Puchalski et al., arXiv 2308.04907",
    url="https://arxiv.org/abs/2308.04907",
)

source(
    "pveducation-intrinsic-carriers",
    "PVEducation, Intrinsic Carrier Concentration",
    url="https://www.pveducation.org",
)

source("rank-1962", "Rank, Eastman, Rao and Wiggins", year=1962)

source(
    "reich-pka-tables",
    "Reich, pKa tables, organicchemistrydata.org/hansreich/resources/pka (DMSO p.7, water p.9)",
)

source("rocher-casterline-2011", "Rocher-Casterline and others 2011", year=2011)

source(
    "rolston-nist-sp958",
    "Rolston, NIST SP 958",
    url="https://nvlpubs.nist.gov/nistpubs/sp958-lide/html/331-333.html",
)

source(
    "romani-2022",
    "Romani et al., ApJL 934, L17 (2022), arXiv:2207.05124",
    year=2022,
    url="https://arxiv.org/abs/2207.05124",
)

source("rubincam-2015", "Rubincam (NASA, 2015), quoting Lambeck and Bills and Ray", year=2015)

source("russell-1916", "Russell 1916, ApJ 43, 103", year=1916)

source("sakashita-2012", "Sakashita 2012, Int. J. Heat Mass Transfer 55, 7312", year=2012)

source(
    "samuri-2026",
    "Samuri et al., Physics Education 61, 015039, Table 1(b)",
    year=2026,
    url="https://iopscience.iop.org/article/10.1088/1361-6552/ae2e73/pdf#page=7",
)

source("schaffer-2007", "Schaffer et al. 2007, bulk value, mean of 21 beads", year=2007)

source(
    "schumacher-vehse-1962",
    "Schumacher and Vehse, J. Phys. Soc. Japan 17, suppl. B-I, 460 (1962), sodium at 77 K",
    year=1962,
)

source(
    "segur-oberstar-1951",
    "J. B. Segur and H. E. Oberstar, Ind. Eng. Chem. 43, 2117",
    year=1951,
)

source(
    "selmi-2025",
    "Selmi et al., Planetary Science Journal 6, 26, section 4.1 and Table 4",
    year=2025,
    url="https://doi.org/10.3847/PSJ/ada563",
)

source(
    "serenelli-basu-2010",
    "Serenelli and Basu, ApJ 719, 865 (2010), arXiv:1006.0244",
    year=2010,
    url="https://arxiv.org/abs/1006.0244",
)

source(
    "serway-jewett",
    "Serway and Jewett, Physics for Scientists and Engineers, coefficients of friction",
)

source(
    "shue-1997",
    "Shue et al., A new functional form to study the solar wind control of the magnetopause "
    "size and shape, J. Geophys. Res. 102, 9497 (1997), eq. 12 and Table 1",
    doi="10.1029/97JA00196",
    year=1997,
)

source("skomski-2001", "Skomski, Lecture Notes in Physics 569 (2001), pp. 204-231", year=2001)

source("smith-harlow-1963", "Smith and Harlow 1963, via Wikipedia", year=1963)

source("sno-2002", "SNO", year=2002)

source(
    "sparc-2016",
    "Lelli, McGaugh, Schombert 2016, AJ 152, 157 (SPARC), astroweb.cwru.edu/SPARC",
    year=2016,
)

source(
    "steck-rubidium-87",
    "Steck, Rubidium 87 D Line Data",
    url="https://steck.us/alkalidata/rubidium87numbers.pdf",
)

source(
    "steck-sodium",
    "Steck, Sodium D Line Data",
    url="https://steck.us/alkalidata/sodiumnumbers.pdf",
)

source(
    "stephenson-2016",
    "Stephenson, Morrison and Hohenkerk, Proc. R. Soc. A 472, 20160404",
    year=2016,
)

source(
    "steigman-2012",
    "Steigman, Dasgupta and Beacom, Phys. Rev. D 86, 023506 (2012), arXiv:1204.3622",
    year=2012,
    doi="10.1103/PhysRevD.86.023506",
)

source("straumanis-yu-1969", "Straumanis and Yu 1969, a(25 C) = 3.61491 A", year=1969)

source("supermagnete-curie", "supermagnete.de, Curie temperature table")

source(
    "teaching-rlc-1908-01891",
    "Table 1 of 'Teaching forced damped oscillator using RLC circuit' (arXiv:1908.01891)",
    url="https://arxiv.org/abs/1908.01891",
)

source(
    "torres-andersen-gimenez-2010",
    "Torres, Andersen, and Gimenez, A&A Rev. 18, 67 (2010), arXiv:0908.2624",
    year=2010,
    url="https://arxiv.org/abs/0908.2624",
)

source("torres-winn-holman-2008", "Torres, Winn and Holman, ApJ 677, 1324", year=2008)

source(
    "tseng-1607-07677",
    "Tseng et al., neutron Bragg scattering from manganese fluoride",
    url="https://arxiv.org/abs/1607.07677",
)

source("unesco-technical-paper-44", "UNESCO technical paper 44, 1983")

source(
    "uri-ele-533",
    "University of Rhode Island ELE 533, Properties of Ge, Si, and GaAs at 300 K",
    url="https://www.ele.uri.edu/Courses/ele533/05/midterm/Physicaldata.html",
)

source("usgs-twri-9-a6", "USGS TWRI 9-A6")

source(
    "vannoni-2010",
    "M. Vannoni, A. Sordini and G. Molesini, Opt. Express 18, 5114",
    year=2010,
)

source(
    "varoquaux-0611405",
    "Varoquaux, arXiv:cond-mat/0611405: v_L about 60 m/s at low pressure",
    url="https://arxiv.org/abs/cond-mat/0611405",
)

source("vasiliev-1101-1229", "Vasiliev, arXiv:1101.1229", url="https://arxiv.org/abs/1101.1229")

source(
    "verweij-2015",
    "Verweij, MT-24 talk 'Training of LHC dipoles' (2015), slides 2 and 3",
    year=2015,
)

source(
    "van-dongeren-2007",
    "Van Dongeren et al., JGR 112, C02011, shoaling and dissipation of low-frequency waves",
    year=2007,
    url="https://repository.tudelft.nl/file/File_7e9bfd27-f55d-47a7-8b1b-8b8f17000377",
)

source("volkov-2024", "Volkov 2024", year=2024)

source(
    "vydrov-van-voorhis-2010",
    "Meath and others, in Vydrov and Van Voorhis, Phys. Rev. A 81, 062708",
    year=2010,
)

source("wang-chen-2019", "Wang and Chen, ApJ 877, 116", year=2019)

source("weisberg-huang-2016", "Weisberg and Huang, ApJ 829, 55", year=2016)

source(
    "whytock-1977",
    "Whytock et al., J. Chem. Phys. 66 (1977), NTRS 19770044144: k = 5.44e-19 T^2.50 exp(-608/T)",
    year=1977,
)

source("wikipedia-element-elasticity", "Wikipedia, Elastic properties of the elements")

source("wikipedia-element-heat-capacities", "Wikipedia, Heat capacities of the elements, Cu, CRC")

source(
    "wikipedia-doping",
    "Wikipedia, Doping (semiconductor)",
    url="https://en.wikipedia.org/wiki/Doping_(semiconductor)",
)

source("wikipedia-element-infoboxes", "Wikipedia, element infoboxes")

source(
    "wikipedia-element-transport",
    "Wikipedia, Thermal conductivities / Electrical resistivities of the elements, 300 K",
)

source(
    "wikipedia-heats-of-fusion",
    "Wikipedia, Heats of fusion of the elements (data page)",
)

source("wikipedia-hydrogen-selenide", "Wikipedia, hydrogen selenide, 231.90 K")

source("wikipedia-hydrogen-telluride", "Wikipedia, hydrogen telluride, 270.9 K")

source("wikipedia-infrared-correlation", "Wikipedia, Infrared spectroscopy correlation table")

source(
    "wikipedia-kinetic-isotope-effect",
    "Wikipedia, Kinetic isotope effect",
    url="https://en.wikipedia.org/wiki/Kinetic_isotope_effect",
)

source("wikipedia-sodium-fluoride", "Wikipedia, Sodium fluoride")

source("wikipedia-silver-chloride", "Wikipedia, Silver chloride")

source("wikipedia-magnesium-oxide", "Wikipedia, Magnesium oxide")

source(
    "wikipedia-magnetic-susceptibility",
    "Wikipedia, Magnetic susceptibility",
    url="https://en.wikipedia.org/wiki/Magnetic_susceptibility",
)

source("wikipedia-potassium-chloride", "Wikipedia, Potassium chloride")

source(
    "wikipedia-sodium-chloride",
    "Wikipedia, Sodium chloride",
    url="https://en.wikipedia.org/wiki/Sodium_chloride",
)

source(
    "wikipedia-speed-of-sound",
    "Wikipedia, Speed of sound",
    url="https://en.wikipedia.org/wiki/Speed_of_sound",
)

source("wikipedia-sun", "Wikipedia, Sun")

source(
    "wikipedia-thermal-diffusivity",
    "Wikipedia, Thermal diffusivity",
    url="https://en.wikipedia.org/wiki/Thermal_diffusivity",
)

source("wikipedia-thermal-expansion", "Wikipedia, Thermal expansion")

source("wikipedia-viscosity", "Wikipedia, Viscosity", url="https://en.wikipedia.org/wiki/Viscosity")

source(
    "wikipedia-water-data",
    "Wikipedia, Water (data page)",
    url="https://en.wikipedia.org/wiki/Water_(data_page)",
)

source(
    "williams-1994",
    "Williams 1994 fit, 15.94887 + 34.45770, via Wikipedia, Axial precession",
    year=1994,
)

source("williams-boggs-2016", "Williams and Boggs", year=2016)

source(
    "williams-pka-tables",
    "Williams, pKa Data, organicchemistrydata.org/hansreich/resources/pka, pages 7 and 9",
)

source(
    "wood-1973",
    "L. A. Wood, J. Res. Natl. Bur. Stand. 77A, 171 (1973), natural rubber and dicumyl peroxide",
    year=1973,
)

source(
    "world-geodetic-system-1984",
    "World Geodetic System 1984",
    url="https://earth-info.nga.mil/?action=wgs84&dir=wgs84",
)

source("zachwieja-1501-01141", "Zachwieja et al. 2012", url="https://arxiv.org/abs/1501.01141")

source("zanotto-1998", "E. D. Zanotto, Am. J. Phys. 66, 392", year=1998)


@theorem
def codata_key_keeps_its_edition():
    """Looking up the CODATA key gives the same registered 2022 edition."""
    return source(codata_2022.key) == codata_2022


@theorem
def planck_releases_are_separate_sources():
    """The overview and cosmological-parameters papers have distinct source keys."""
    return planck_2018_i.key != planck_2018_vi.key


source(
    "avdiaj-delija-2022",
    "Avdiaj and Delija, Acta IMEKO 11",
    year=2022,
    doi="10.21014/acta_imeko.v11i2.1153",
)

source(
    "iers-numerical-standards",
    "IERS numerical standards",
    url="https://hpiers.obspm.fr/eop-pc/models/constants.html",
)

source("kittel-kroemer-1980", "Kittel and Kroemer, Thermal Physics", edition="2nd", year=1980)

source(
    "kozhevnikov-niobium",
    "Kozhevnikov et al., Equilibrium Properties of the Mixed State in Superconducting Niobium "
    "in a Transverse Magnetic Field",
    url="https://misportal.jlab.org/sti/publications/14291/attachments/558/"
    "Kozhevnikov2018_Article_EquilibriumPropertiesOfTheMixedState_nomarkings.pdf",
)

source(
    "mcfadden-2511-02913",
    "McFadden et al., arXiv:2511.02913",
    url="https://arxiv.org/abs/2511.02913",
)

source("nolt-1987", "Nolt et al., as tabulated by Rinsland et al. (1993), Table II", year=1987)

source(
    "panos-perez-2015",
    "Paños and Pérez, calorimetric argon",
    year=2015,
    doi="10.1088/0143-0807/36/5/055033",
)

source(
    "refsdal-1964",
    "Refsdal, The gravitational lens effect, MNRAS 128, 295",
    doi="10.1093/mnras/128.4.295",
    year=1964,
)

source(
    "rinsland-1993",
    "Rinsland et al., J. Mol. Spectrosc. 159, 274-278",
    year=1993,
    url="https://diverdi.colostate.edu/C372/experiments/ro-vib%20spectra%20of%201HCl%20and%202HCl/"
    "references/j_mol_spect_1993_v159_p1274.pdf",
)

source("birch-1991", "Birch, J. Opt. Soc. Am. A 8, 647", year=1991, doi="10.1364/JOSAA.8.000647")

source(
    "lee-2016", "Lee et al., Applied Optics 55, 6285-6291", year=2016, doi="10.1364/AO.55.006285"
)

source(
    "merck-index-13",
    "The Merck Index, as quoted by PubChem",
    edition="13th",
    year=2001,
    url="https://pubchem.ncbi.nlm.nih.gov/compound/Sodium",
)

source(
    "nist-sodium-atomic-weight",
    "NIST Atomic Weights and Isotopic Compositions for Sodium",
    url="https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ascii=html&ele=Na",
)

source(
    "sutherland-1967",
    "Sutherland et al., J. Opt. Soc. Am. 57, 645",
    year=1967,
    doi="10.1364/JOSA.57.000645",
)

source(
    "baig-1995", "Baig et al., J. Phys. B 28, Table 2", year=1995, doi="10.1088/0953-4075/28/8/007"
)

source(
    "xie-2005",
    "Xie and Pfister, Low-frequency measurements of electro-optic coefficients of Na:KTP and RTA,"
    " arXiv:physics/0507123, the KTP value it quotes",
    year=2005,
    url="https://arxiv.org/abs/physics/0507123",
)

source(
    "solaro-2020",
    "Solaro et al., Phys. Rev. Lett. 125, 123003, Table I, arXiv:2005.00529",
    year=2020,
    doi="10.1103/PhysRevLett.125.123003",
)

source(
    "bai-2023",
    "Bai et al., Quantum defects of nF levels of Cs Rydberg atoms, Phys. Rev. A 108, 022804,"
    " arXiv:2304.07974",
    year=2023,
    doi="10.1103/PhysRevA.108.022804",
)

source(
    "ciocca-1992",
    "Ciocca et al., Phys. Rev. A 45, 4720, as tabulated by Sansonetti",
    year=1992,
    url="https://www.nist.gov/system/files/documents/srd/jpcrd3720081763p.pdf",
)

source(
    "nist-xray-2003",
    "Deslattes et al., NIST X-Ray Transition Energies",
    year=2003,
    url="https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=All&trans=KL3&units=eV",
)

source(
    "risberg-1956",
    "Risberg, Ark. Fys. 10, 583, as tabulated by Sansonetti",
    year=1956,
    url="https://www.nist.gov/system/files/documents/srd/jpcrd3720081763p.pdf",
)

source(
    "dally-statics-buckling",
    "Dally et al., Mechanics I: Statics",
    url="https://huginn.eng.umd.edu/ebooks/staticsF2016/resources/_pdfs_/StaticsF16S17__.pdf",
)

source(
    "desi-2024-vi",
    "DESI 2024 VI: Cosmological Constraints from the Measurements of Baryon Acoustic Oscillations",
    edition="arXiv v3",
    url="https://arxiv.org/abs/2404.03002v3",
)

source(
    "eberhardt-granite",
    "Eberhardt et al., Identifying crack initiation and propagation thresholds in brittle rock",
    year=1998,
    doi="10.1139/cgj-35-2-222",
)

source(
    "nist-sp-250-1046",
    "NIST SP 250-1046, sample calibration report",
    url="https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=830939#page=47",
)

source(
    "tey-2008", "Tey et al., single-atom extinction spectrum", year=2008, doi="10.1038/nphys1096"
)

source(
    "volz-schmoranzer-1996",
    "Volz and Schmoranzer, Physica Scripta T65",
    year=1996,
    doi="10.1088/0031-8949/1996/T65/007",
)

source(
    "daimon-masumura-2007",
    "Daimon and Masumura, Applied Optics 46, 3811",
    year=2007,
    doi="10.1364/AO.46.003811",
)

source(
    "malek-super-k",
    "Malek, Super-Kamiokande thesis",
    url="https://www-sk.icrr.u-tokyo.ac.jp/sk/_pdf/articles/malek-thesis.pdf",
)

source("johnson-graham-2003", "Johnson and Graham, High-Speed Signal Propagation", year=2003)

source(
    "jensign-coax-pulse",
    "JenSign, cable pulse speed measurement",
    url="https://www.jensign.com/Discovery/cablespeed/index.html",
)

source(
    "keysight-5992-0604",
    "Keysight, Techniques for Advanced Cable Testing",
    edition="5992-0604",
    url="https://www.keysight.com/zz/en/assets/7018-04773/application-notes/5992-0604.pdf",
)

cumin_aisi321_2023 = source(
    "cumin-aisi321-2023",
    "Cumin et al., Statistical analysis of different mathematical models for stress-strain "
    "curves of AISI 321 stainless steel",
    year=2023,
    url="https://hrcak.srce.hr/300999",
)

maric_aisi321_2022 = source(
    "maric-aisi321-2022",
    "Marić et al., Quality Analysis of AISI 321 Welds of Bellow Compensators Used in Shipbuilding",
    year=2022,
    doi="10.3390/jmse10040452",
)

xu_7050_2026 = source(
    "xu-7050-2026",
    "Xu et al., Effects of Hot Compression Parameters on Flow Behavior and Microstructural "
    "Evolution of 7050 Aluminum Alloy",
    year=2026,
    doi="10.3390/met16070733",
)

dantuono_fatigue_2019 = source(
    "dantuono-fatigue-2019",
    "D'Antuono, An analytical relation between Weibull's and Basquin's laws for smooth and "
    "notched specimens and application to constant amplitude fatigue",
    year=2019,
    url="https://arxiv.org/abs/1909.10741",
)

waterloo_sae1015_keshavan = source(
    "waterloo-sae1015-keshavan",
    "Waterloo FD&E archive, normalized SAE 1015 tensile data digitized from Keshavan's 1967 thesis",
    url="https://fde.uwaterloo.ca/Fde/Materials/Steel/Lowcarbon/sae1015KeshavanTens.html",
)

waterloo_sae1045_rexnord = source(
    "waterloo-sae1045-rexnord",
    "SAE FD&E and Rexnord, normalized SAE 1045 strain-life data, Waterloo FD&E archive",
    year=1999,
    url="https://fde.uwaterloo.ca/Fde/Materials/Steel/Sae1045/sae1045_187BHN.html",
)

illg_naca_tn_3866 = source(
    "illg-naca-tn-3866",
    "Illg, Fatigue tests on notched and unnotched sheet specimens",
    edition="NACA Technical Note 3866",
    year=1956,
    url="https://ntrs.nasa.gov/citations/19930084699",
)

source(
    "safford-1960-boron",
    "Safford et al., Phys. Rev. 119, 1291 (1960), IAEA EXFOR 11234004",
    year=1960,
    url="https://github.com/IAEA-NDS/exfor_master/blob/main/exforall/112/11234.x4",
)

source(
    "siiskonen-2011-water",
    "Siiskonen et al., Phys. Med. Biol. 56 (2011) 2367-2374, IAEA Stopping Power Sn2011",
    year=2011,
    url="https://doi.org/10.1088/0031-9155/56/8/003",
)

source(
    "woo-2007-mgf2",
    "Woo et al., Wideband Antireflection Coatings of Porous MgF₂ Films",
    doi="10.3938/JKPS.51.1501",
    year=2007,
)
source(
    "kennelly-1915-copper",
    "Kennelly, Laws and Pierce, Experimental Researches on Skin Effect in Conductors, Table III",
    doi="10.1109/PAIEE.1915.6590785",
    year=1915,
)
source(
    "liew-2014-copper-loss",
    "Liew et al., Signal Transmission Loss due to Copper Surface Roughness in "
    "High-Frequency Region",
    url="https://www.electronics.org/system/files/technical_resource/E15%26S25_02.pdf",
    year=2014,
)

source(
    "fresnel-crew-1900",
    "Fresnel, Memoir on the Diffraction of Light, in Crew, The Wave Theory of Light",
    year=1900,
    url="https://archive.org/details/wavetheoryofligh00crewrich",
)

source(
    "bernardin-mudawar-1999",
    "Bernardin and Mudawar, The Leidenfrost Point",
    year=1999,
    url="https://engineering.purdue.edu/mudawar/files/articles-all/1999/1999_10.pdf",
)

source(
    "biance-clanet-quere-2003",
    "Biance, Clanet, and Quéré, Leidenfrost drops",
    year=2003,
    doi="10.1063/1.1572161",
)

source(
    "li-weisensee-2022",
    "Li and Weisensee, Droplet impact and Leidenfrost dynamics on a heated post",
    year=2022,
    url="https://arxiv.org/abs/2209.07784",
)

source(
    "pacheco-vazquez-2021",
    "Pacheco-Vázquez et al., The triple Leidenfrost effect",
    year=2021,
    url="https://arxiv.org/abs/2107.00438",
)

source(
    "handbook-of-mineralogy",
    "Handbook of Mineralogy, Mineral Data Publishing",
    url="https://www.handbookofmineralogy.org/",
)
source(
    "wright-goniometer-1913",
    "F. E. Wright, An electrical goniometer furnace, J. Wash. Acad. Sci. 3, 396-401",
    year=1913,
    url="https://archive.org/details/yearbookcarnegie121913carn",
)
source(
    "britannica-quartz-1911",
    "Encyclopædia Britannica, Quartz",
    year=1911,
    url="https://en.wikisource.org/wiki/1911_Encyclop%C3%A6dia_Britannica/Quartz",
)
source(
    "ahtee-1969",
    "M. Ahtee, Lattice constants of some binary alkali halide solid solutions, "
    "Ann. Acad. Sci. Fennicae A VI 313, 1-11, via the Crystallography Open Database",
    year=1969,
    url="https://www.crystallography.net/cod/9009742.html",
)
source(
    "barrett-wallace-1954",
    "W. T. Barrett and W. E. Wallace, Studies of NaCl-KCl Solid Solutions. I, JACS 76, 366-369",
    year=1954,
    doi="10.1021/ja01631a014",
)

source(
    "barrett-meyer-1964",
    "Barrett and Meyer, X-Ray Diffraction Study of Solid Argon",
    year=1964,
    url="https://pubs.aip.org/aip/jcp/article-abstract/41/4/1078/208500",
)

source(
    "may-berg-moldover-2007",
    "May, Berg and Moldover, viscosity ratios for argon, krypton, xenon and helium",
    year=2007,
    url="https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=830996",
)

source(
    "nieto-de-castro-roder-1981",
    "Nieto de Castro and Roder, Absolute Determination of the Thermal Conductivity of Argon",
    year=1981,
    url="https://nvlpubs.nist.gov/nistpubs/jres/086/jresv86n3p293_A1b.pdf",
)

source(
    "nist-argon-atomic-weight",
    "NIST Atomic Weights and Isotopic Compositions for Argon",
    url="https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=Ar",
)

source(
    "hilborn-1982",
    "Hilborn, Einstein coefficients, cross sections, f values, dipole moments, and all that, "
    "Am. J. Phys. 50, 982 (1982), arXiv:physics/0202029",
    doi="10.1119/1.12937",
    year=1982,
)

source(
    "nist-asd-5.12",
    "Kramida, Ralchenko, Reader, and NIST ASD Team, NIST Atomic Spectra Database",
    edition="5.12",
    year=2024,
    url="https://physics.nist.gov/cgi-bin/ASD/levels_form.html",
)

source(
    "nist-monograph-175",
    "Burns et al., NIST Monograph 175, ITS-90 thermocouple reference functions and tables",
    year=1993,
    url="https://doi.org/10.6028/NIST.MONO.175",
)

source(
    "newnham-thermoelectricity",
    "R. E. Newnham, Properties of Materials, Table 21.1",
    year=2005,
    url="https://www.xray.cz/kryst/fyzikalni_krystalografie_b.pdf#page=248",
)
source(
    "burkov-thermopower-scale",
    "A. T. Burkov, A. I. Fedotov and S. V. Novikov, Methods and Apparatus for "
    "Measuring Thermopower, Table 1",
    year=2016,
    url="https://www.intechopen.com/chapters/53165",
)
source(
    "amagai-platinum-thomson",
    "Amagai et al., Precise measurement of absolute Seebeck coefficient "
    "from Thomson effect, AIP Advances 9, 065312",
    year=2019,
    url="https://aipp.silverchair-cdn.com/article-minimal/22205",
)
source(
    "nichol-ackland-alkali",
    "A. Nichol and G. J. Ackland, Physical Review B 93, 184101, Table I",
    year=2016,
    url="https://doi.org/10.1103/PhysRevB.93.184101",
)
source(
    "usgs-crystal-data",
    "Robie et al., X-ray Crystallographic Data for Minerals, USGS TEI-830, Elements table",
    url="https://pubs.usgs.gov/tei/830/report.pdf#page=9",
)
source(
    "deac-metal-thermopower",
    "I. Deac, Transport Phenomena, lecture 6, thermopower table from Mizutani",
    url="https://phys.ubbcluj.ro/~iosif.deac/courses/TPS/transport_phenomena_6.pdf#page=21",
)

source(
    "kumagai-fujiwara-1983-sphere",
    "Kumagai and Fujiwara, On the Motion of Spheres in Fluid at Low Reynolds Numbers, Part 1",
    doi="10.1299/jsme1958.26.1900",
    year=1983,
)
source(
    "saddoughi-veeravalli-1994-spectra",
    "Saddoughi and Veeravalli, Local isotropy in turbulent boundary layers at high Reynolds number",
    doi="10.1017/S0022112094001370",
    year=1994,
)
source(
    "hansch-nobel-2005",
    "Hansch, Passion for precision, Nobel lecture (2005), Rev. Mod. Phys. 78, 1297 (2006), "
    "p. 166: the hydrogen 1S-2S frequency measured in 1999 and 2003",
    url="https://www.nobelprize.org/uploads/2018/06/hansch-lecture.pdf",
)
source(
    "hu-koochesfahani-2011-cylinder",
    "Hu and Koochesfahani, Thermal effects on the wake of a heated circular cylinder "
    "operating in mixed convection regime",
    doi="10.1017/jfm.2011.313",
    year=2011,
)
source(
    "bruno-carbone-2013-solar-wind",
    "Bruno and Carbone, The Solar Wind as a Turbulence Laboratory, Living Reviews in Solar "
    "Physics 10, 2, section 3.1.1 and Figure 43: spectral slopes of interplanetary fluctuations",
    doi="10.12942/lrsp-2013-2",
    year=2013,
)
source(
    "jhtdb-isotropic1024",
    "Johns Hopkins Turbulence Databases, forced isotropic turbulence on a 1024^3 grid (Wan, "
    "Chen, Eyink, Meneveau), README-isotropic: statistics averaged from t = 0 to 10.056",
    url="https://turbulence.idies.jhu.edu/docs/isotropic/README-isotropic.pdf",
)

source(
    "peterson-2006",
    "Peterson, Hummel, Pauls, Armstrong, Benson, Gilbreath, Hindsley, Hutter, Johnston, "
    "Mozurkewich and Schmitt, Astrophys. J. 636, 1087, Table 2: Altair as a turning star, "
    "resolved with long-baseline interferometry",
    year=2006,
    doi="10.1086/497981",
)
source(
    "monnier-2007",
    "Monnier, Zhao, Pedretti, Thureau, Ireland, Muirhead, Berger, Millan-Gabet, Van Belle, ten "
    "Brummelaar, McAlister, Ridgway, Turner, Sturmann, Sturmann and Berger, Science 317, 342, "
    "Table 1: an image of Altair's surface, and the turning star fitted to it",
    year=2007,
    doi="10.1126/science.1143205",
)

keio_glucose_2006 = source(
    "baba-2006-keio-glucose",
    "Baba et al., Construction of Escherichia coli K-12 in-frame, single-gene knockout mutants",
    url="https://doi.org/10.1038/msb4100050",
    year=2006,
)

source(
    "miszuda-2022",
    "Miszuda et al., The eclipsing binary systems with delta Scuti component - II. AB Cas, "
    "MNRAS 514, 622 (2022), Tables 1 and A1 and section 5, "
    "arXiv:2204.12532",
    year=2022,
    doi="10.1093/mnras/stac1197",
)

source(
    "mandel-agol-2002-transits",
    "Mandel and Agol, Analytic Light Curves for Planetary Transit Searches, ApJ 580, L171 "
    "(2002), section 6: quadratic limb-darkening coefficients fitted to the HST light curve of "
    "the transit of HD 209458 b",
    doi="10.1086/345520",
    year=2002,
)
source(
    "iliev-2006-codes-comparison",
    "Iliev et al., Cosmological radiative transfer codes comparison project - I, MNRAS 371, 1057 "
    "(2006), test 1: the case B recombination coefficient of hydrogen at 10,000 K",
    doi="10.1111/j.1365-2966.2006.10775.x",
    year=2006,
)

source(
    "yako-2005",
    "Yako et al., Determination of the Gamow-Teller quenching factor from charge exchange "
    "reactions on 90Zr, Phys. Lett. B 615, 193 (2005), arXiv:nucl-ex/0411011",
    year=2005,
    doi="10.1016/j.physletb.2005.04.032",
)

source(
    "espenak-moon-orbit",
    "Espenak, Eclipses and the Moon's Orbit, NASA Goddard Space Flight Center: the sidereal "
    "month of 27.32166 days, the anomalistic month of 27.55455 days, and 8.85 years for the line "
    "of apsides to go round",
    url="https://eclipse.gsfc.nasa.gov/SEhelp/moonorbit.html",
)
