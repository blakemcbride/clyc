;;; [Clyc] EXTENSION, group :qualitative. Facts that OpenCyc does not have.
;;;
;;; South, west, southeast and southwest. OpenCyc says in their comments that
;;; (#$southOf X Y) means the same as (#$northOf Y X), and marks them as
;;; relations to be rewritten, but has nothing that does it: with
;;; (#$southOf A B) stored, the server does not know (#$northOf B A). A
;;; #$genlInverse link each way makes each pair one relation read from
;;; either end. They are links between predicates, so they are stated where
;;; every microtheory sees them.
(:in #$UniversalVocabularyMt)
(#$genlInverse #$southOf #$northOf)
(#$genlInverse #$northOf #$southOf)
(#$genlInverse #$westOf #$eastOf)
(#$genlInverse #$eastOf #$westOf)
(#$genlInverse #$southeastOf #$northwestOf)
(#$genlInverse #$northwestOf #$southeastOf)
(#$genlInverse #$southwestOf #$northeastOf)
(#$genlInverse #$northeastOf #$southwestOf)
