import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.EntropyBasics

-- SPDX-License-Identifier: Apache-2.0

-- Share the abstract partition and word entropy lemmas.
namespace Quartic3.Rank
export Cubic81.Rank (
  table table_mul table_sum_one table_nonneg negMulLog_cross table_cross
  table_log_card table_error table_normalize table_zero negMulLog_le_table table_log_card_add
  table_error_add table_joint table_joint_add Label pair Reads
  mass entropy given label_of_measurable label_const reads_fst
  reads_snd reads_post mass_nonneg mass_pre entropy_pre entropy_pair
  entropy_swap entropy_assoc entropy_ae entropy_pair_of_reads sum_fiber mass_row
  entropy_pair_ge entropy_le_of_reads entropy_equiv given_nonneg given_of_reads given_chain
  given_pre entropy_pair_subadd given_pair_le given_mono given_subadd mass_total
  entropy_card_add given_card given_le_given_add given_triangle entropy_le_add_given entropy_restrict
  given_restrict given_ae label_ne exists_decoder entropy_nonneg entropy_log_card
  entropy_subadd given_le_entropy entropy_unit errCost errCost_continuous entropy_event
  given_discrepancy given_fano entropy_decode block word reads_block
  block_reads word_reads block_reads_block word_reads_word reads_shift word_one_reads
  reads_word_one label_block rate entropy_block_zero entropy_word_zero entropy_word_one
  block_succ_equiv entropy_block_succ entropy_word_succ given_block_succ given_block_le entropy_block_le
  entropy_word_add entropy_word_subadd entropy_word_bdd rate_tendsto rate_le_div rate_nonneg
  rate_le_entropy rate_mul_le rate_le_of_linear given_word_step_le entropy_word_step_bound rate_le_word_step
  entropy_word_step_lower given_word_step_lower entropy_word_pair rate_pair_le rate_mono rate_iterate
  rate_pre_commute entropy_past_transfer entropy_past_upper rate_zero_of_past given_le_of_reads given_reads_chain
  info_transfer info_word_bound exists_low_step Decodes errCost_small decoder_step
  decodes_of_rate rate_le_error rate_tendsto_zero_of_near given_past_anti FromPast rate_zero_from_past
  rate_zero_of_leaf word_bound_by_approximants
)
end Quartic3.Rank

namespace Quartic3.Rank.Label
export Cubic81.Rank.Label (
  pre pair event post measurable word
)
end Quartic3.Rank.Label

namespace Quartic3.Rank.Reads
export Cubic81.Rank.Reads (
  refl trans pair decoder pre words
)
end Quartic3.Rank.Reads

namespace Quartic3.Rank.Decodes
export Cubic81.Rank.Decodes (
  full
)
end Quartic3.Rank.Decodes

namespace Quartic3.Rank.FromPast
export Cubic81.Rank.FromPast (
  given_zero comp_approx
)
end Quartic3.Rank.FromPast

