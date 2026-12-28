;;; [Clyc] EXTENSION, group :units. Conversion facts that OpenCyc does not have.
;;;
;;; (#$unitMultiplicationFactor SMALL BIG N): there are N SMALLs in one BIG.
;;; The numbers are the legal definitions and exact (one inch is 25.4 mm, one
;;; pound 0.45359237 kg), written as whole numbers where a small enough unit
;;; exists and as decimals otherwise; where the definition is no finite
;;; decimal the line says so. Units with a metric prefix, (#$Kilo #$Meter),
;;; and (#$PerFn A B) need no fact: clyc-units.lisp works those out. A named
;;; unit that is such a combination is tied to it with the factor 1.
;;; No currencies: rates change.

;;; Length
(#$unitMultiplicationFactor #$Meter #$Kilometer 1000)
(#$unitMultiplicationFactor #$Micron #$Meter 1000000)
(#$unitMultiplicationFactor #$Angstrom #$Micron 10000)
(#$unitMultiplicationFactor #$Micron #$Inch 25400)
(#$unitMultiplicationFactor #$Inch #$Foot-UnitOfMeasure 12)
(#$unitMultiplicationFactor #$Foot-UnitOfMeasure #$Yard-UnitOfDistance 3)
(#$unitMultiplicationFactor #$Yard-UnitOfDistance #$Mile 1760)
(#$unitMultiplicationFactor #$Foot-UnitOfMeasure #$Fathom 6)
(#$unitMultiplicationFactor #$Yard-UnitOfDistance #$Furlong 220)
(#$unitMultiplicationFactor #$Inch #$Rod-UnitOfDistance 198)
(#$unitMultiplicationFactor #$Mile #$League-Distance 3)
(#$unitMultiplicationFactor #$Meter #$NauticalMile 1852)
(#$unitMultiplicationFactor #$Meter #$AstronomicalUnit 149597870700)
(#$unitMultiplicationFactor #$Meter #$LightYear 9460730472580800)

;;; Mass
(#$unitMultiplicationFactor #$Milligram #$Gram 1000)
(#$unitMultiplicationFactor #$Gram #$Kilogram 1000)
(#$unitMultiplicationFactor #$Kilogram #$MetricTon 1000)
(#$unitMultiplicationFactor #$Milligram #$Pound-UnitOfMass 453592.37)
(#$unitMultiplicationFactor #$Ounce #$Pound-UnitOfMass 16)
(#$unitMultiplicationFactor #$Grain-UnitOfMass #$Pound-UnitOfMass 7000)
(#$unitMultiplicationFactor #$Grain-UnitOfMass #$Ounce-Troy 480)
(#$unitMultiplicationFactor #$Ounce-Troy #$MillionOuncesTroy 1000000)
(#$unitMultiplicationFactor #$Pound-UnitOfMass #$ShortTon 2000)

;;; Area
(#$unitMultiplicationFactor #$SquareNanoMeter #$SquareCentimeter 100000000000000)
(#$unitMultiplicationFactor #$SquareCentimeter #$SquareMeter 10000)
(#$unitMultiplicationFactor #$SquareMeter #$Are-UnitOfArea 100)
(#$unitMultiplicationFactor #$Are-UnitOfArea #$Hectare 100)
(#$unitMultiplicationFactor #$Hectare #$SquareKilometer 100)
(#$unitMultiplicationFactor #$SquareCentimeter #$SquareInch 6.4516)
(#$unitMultiplicationFactor #$SquareInch #$SquareFoot 144)
(#$unitMultiplicationFactor #$SquareFoot #$SquareYard 9)
(#$unitMultiplicationFactor #$SquareYard #$Acre 4840)
(#$unitMultiplicationFactor #$Acre #$SquareMile 640)

;;; Volume. The gallon, quart, pint, cup, fluid ounce and spoons are the
;;; United States measures; the barrel is the oil barrel of 42 gallons.
(#$unitMultiplicationFactor #$CubicMillimeter #$CubicCentimeter 1000)
(#$unitMultiplicationFactor #$CubicCentimeter #$Liter 1000)
(#$unitMultiplicationFactor #$Liter #$CubicMeter 1000)
(#$unitMultiplicationFactor #$CubicMeter #$CubicKilometer 1000000000)
(#$unitMultiplicationFactor #$CubicMillimeter #$CubicInch 16387.064)
(#$unitMultiplicationFactor #$CubicInch #$CubicFoot 1728)
(#$unitMultiplicationFactor #$CubicInch #$Gallon-US 231)
(#$unitMultiplicationFactor #$Quart-US #$Gallon-US 4)
(#$unitMultiplicationFactor #$Pint-US #$Quart-US 2)
(#$unitMultiplicationFactor #$Cup-UnitOfVolume #$Pint-US 2)
(#$unitMultiplicationFactor #$Ounce-UnitOfVolume #$Cup-UnitOfVolume 8)
(#$unitMultiplicationFactor #$Tablespoon-UnitOfVolume #$Ounce-UnitOfVolume 2)
(#$unitMultiplicationFactor #$Teaspoon-UnitOfVolume #$Tablespoon-UnitOfVolume 3)
(#$unitMultiplicationFactor #$Gallon-US #$Barrel-UnitOfVolume 42)
(#$unitMultiplicationFactor #$Barrel-UnitOfVolume #$MillionBarrels 1000000)
(#$unitMultiplicationFactor #$MillionBarrels #$BillionBarrels 1000)
(#$unitMultiplicationFactor #$CubicMillimeter #$Gallon-Imperial 4546090)

;;; Time: what OpenCyc leaves out
(#$unitMultiplicationFactor #$MicroSecondsDuration #$MillisecondsDuration 1000)
(#$unitMultiplicationFactor #$MillisecondsDuration #$SecondsDuration 1000)
(#$unitMultiplicationFactor #$DaysDuration #$WeeksDuration 7)
(#$unitMultiplicationFactor #$WeeksDuration #$FortnightsDuration 2)
(#$unitMultiplicationFactor #$MonthsDuration #$QuartersDuration 3)
(#$unitMultiplicationFactor #$YearsDuration #$DecadesDuration 10)
(#$unitMultiplicationFactor #$DecadesDuration #$CenturiesDuration 10)
(#$unitMultiplicationFactor #$CenturiesDuration #$MillenniaDuration 10)

;;; Speed: the named units are the combinations
(#$unitMultiplicationFactor #$MetersPerSecond (#$PerFn #$Meter #$SecondsDuration) 1)
(#$unitMultiplicationFactor #$CentimetersPerSecond (#$PerFn (#$Centi #$Meter) #$SecondsDuration) 1)
(#$unitMultiplicationFactor #$KilometersPerHour (#$PerFn #$Kilometer #$HoursDuration) 1)
(#$unitMultiplicationFactor #$MilesPerHour (#$PerFn #$Mile #$HoursDuration) 1)
(#$unitMultiplicationFactor #$InchesPerHour (#$PerFn #$Inch #$HoursDuration) 1)
(#$unitMultiplicationFactor #$InchesPerYear (#$PerFn #$Inch #$YearsDuration) 1)
(#$unitMultiplicationFactor #$Knot-Speed (#$PerFn #$NauticalMile #$HoursDuration) 1)

;;; Energy. The calorie is the thermochemical one (4.184 J), the British
;;; thermal unit the International Table one.
(#$unitMultiplicationFactor #$Joule #$KilowattHour 3600000)
(#$unitMultiplicationFactor #$Joule #$GramCalorie 4.184)
(#$unitMultiplicationFactor #$GramCalorie #$Kilocalorie 1000)
(#$unitMultiplicationFactor #$Joule #$BritishThermalUnit 1055.05585262)
(#$unitMultiplicationFactor #$Joule #$ElectronVolt 1.602176634d-19)

;;; Power. Cyc's own comment gives 746 watts for one horsepower.
(#$unitMultiplicationFactor #$Watt #$Kilowatt 1000)
(#$unitMultiplicationFactor #$Watt #$Horsepower 746)

;;; Force
(#$unitMultiplicationFactor #$Dyne #$Newton 100000)
(#$unitMultiplicationFactor #$Newton #$Pound-UnitOfForce 4.4482216152605)

;;; Pressure. Pounds per square inch is no finite decimal in pascals; the
;;; number is right to sixteen digits.
(#$unitMultiplicationFactor #$Barye-UnitOfPressure #$Pascal-UnitOfPressure 10)
(#$unitMultiplicationFactor #$Pascal-UnitOfPressure #$Pieze-UnitOfPressure 1000)
(#$unitMultiplicationFactor #$Pascal-UnitOfPressure #$Bar-UnitOfPressure 100000)
(#$unitMultiplicationFactor #$Pascal-UnitOfPressure #$Atmosphere-UnitOfPressure 101325)
(#$unitMultiplicationFactor #$Pascal-UnitOfPressure #$MM-Hg 133.322387415)
(#$unitMultiplicationFactor #$MM-Hg #$Inch-Hg 25.4)
(#$unitMultiplicationFactor #$Pascal-UnitOfPressure #$PoundsPerSquareInch 6894.757293168361)

;;; Frequency
(#$unitMultiplicationFactor #$Hertz #$Kilohertz 1000)
(#$unitMultiplicationFactor #$Kilohertz #$MegaHertz 1000)
(#$unitMultiplicationFactor #$MegaHertz #$GigaHertz 1000)
(#$unitMultiplicationFactor #$GigaHertz #$TeraHertz 1000)

;;; Angles. Degrees in a radian is no rational number; sixteen digits.
(#$unitMultiplicationFactor #$Second-UnitOfAngularMeasure #$Minute-UnitOfAngularMeasure 60)
(#$unitMultiplicationFactor #$Minute-UnitOfAngularMeasure #$Degree-UnitOfAngularMeasure 60)
(#$unitMultiplicationFactor #$Milliradian #$Radian 1000)
(#$unitMultiplicationFactor #$Degree-UnitOfAngularMeasure #$Radian 57.29577951308232)

;;; Data
(#$unitMultiplicationFactor #$Bit #$Byte 8)

;;; Temperature. A degree Celsius is as large as a kelvin and a degree
;;; Fahrenheit as a degree Rankine, with 1.8 of those to a kelvin. The zero
;;; points differ: (#$unitAbsoluteScaleOffset U1 U2 N) says that the point V
;;; on the scale of U1 is V times the factor, plus N, on the scale of U2.
;;; #$QuantityConversionFn converts a difference of temperature and
;;; #$AbsoluteQuantityConversionFn a temperature.
(#$unitMultiplicationFactor #$DegreeCelsius #$Kelvin 1)
(#$unitAbsoluteScaleOffset #$DegreeCelsius #$Kelvin 273.15)
(#$unitMultiplicationFactor #$DegreeFahrenheit #$DegreeRankine 1)
(#$unitAbsoluteScaleOffset #$DegreeFahrenheit #$DegreeRankine 459.67)
(#$unitMultiplicationFactor #$DegreeRankine #$Kelvin 1.8)
