import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF01Register
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF02Sat
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF08Sol
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF05Digits

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math (Apache-2.0), ShaAV/SF/Assembly/Top
   and the local p457 tape assembly. -/
namespace Conjectures.Bsd.ArenaTopClean

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvTapeFull

theorem tapeTheoryFull_uncond : TapeTheoryFull := by
  have h1 : Tape1RegisterColors := ShaAvTapeP457RegisterColorsFull
  have h2 : Tape2Saturation := ShaAvTapeP457SaturationFull
  have h3 : Tape3Generation := ShaAvTapeP457GenerationFull
  have h4 : Tape4Digits := ShaAvTapeP457DigitsFull
  have h6 : Tape6VerticalSolProfHN := ShaAvTapeP457SolProfHnFull
  constructor
  intro D S
  obtain ⟨t0, hreg, hcol⟩ := h1.exists_reg_colors S
  have hsat : SaturationOk t0 := h2.sat_of_reg S t0 hreg
  have hgen : GenerationOk t0 := h3.gen_of_reg_sat S t0 hreg hsat
  obtain ⟨digit, digAct, hdig⟩ := h4.exists_digits S t0 hreg hsat
  let t1 : TapeFull S := { t0 with digit := digit, digAct := digAct }
  have hreg1 : RegisterOk t1 :=
    ⟨hreg.total_cut, hreg.act_one, hreg.act_add, hreg.act_mul, hreg.len_act_range,
     hreg.take_bot, hreg.take_top, hreg.take_inf, hreg.take_sup, hreg.len_take, hreg.take_act⟩
  have hsat1 : SaturationOk t1 :=
    ⟨hsat.generic_inf, hsat.generic_sup, hsat.len_le_generic, hsat.tendsto_generic,
     hsat.module_sat, hsat.deg_sat, hsat.sat_inf, hsat.generic_sat_le, hsat.generic_sat,
     hsat.le_sat, hsat.le_sat_of_small, hsat.sat_act, hsat.comap_sat_scalar,
     hsat.stable_scalar, hsat.generic_map_le⟩
  have hgen1 : GenerationOk t1 :=
    ⟨hgen.module_gen, hgen.gen_le, hgen.gen_self, hgen.len_gen, hgen.len_support,
     hgen.span_mono, hgen.gen_cover⟩
  obtain ⟨vert, put, hv, hsol, hprof, hhn⟩ :=
    h6.exists_vert_full S t1 hreg1 hsat1 hgen1 hdig
  let t2 : TapeFull S := { t1 with vert := vert, put := put }
  refine ⟨t2, ?_⟩
  exact
    { total_cut := hreg1.total_cut
      act_one := hreg1.act_one
      act_add := hreg1.act_add
      act_mul := hreg1.act_mul
      len_act_range := hreg1.len_act_range
      take_bot := hreg1.take_bot
      take_top := hreg1.take_top
      take_inf := hreg1.take_inf
      take_sup := hreg1.take_sup
      len_take := hreg1.len_take
      take_act := hreg1.take_act
      generic_inf := hsat1.generic_inf
      generic_sup := hsat1.generic_sup
      len_le_generic := hsat1.len_le_generic
      tendsto_generic := hsat1.tendsto_generic
      module_sat := hsat1.module_sat
      deg_sat := hsat1.deg_sat
      sat_inf := hsat1.sat_inf
      generic_sat_le := hsat1.generic_sat_le
      generic_sat := hsat1.generic_sat
      le_sat := hsat1.le_sat
      le_sat_of_small := hsat1.le_sat_of_small
      sat_act := hsat1.sat_act
      comap_sat_scalar := hsat1.comap_sat_scalar
      stable_scalar := hsat1.stable_scalar
      generic_map_le := hsat1.generic_map_le
      module_gen := hgen1.module_gen
      gen_le := hgen1.gen_le
      gen_self := hgen1.gen_self
      len_gen := hgen1.len_gen
      len_support := hgen1.len_support
      span_mono := hgen1.span_mono
      gen_cover := hgen1.gen_cover
      digit_self := hdig.digit_self
      digit_ker := hdig.digit_ker
      digit_prefix := hdig.digit_prefix
      digit_integral := hdig.digit_integral
      digAct_integral := hdig.digAct_integral
      digit_act := hdig.digit_act
      read_sat := hdig.read_sat
      len_read := hdig.len_read
      deg_read := hdig.deg_read
      read_mono := hdig.read_mono
      read_map := hdig.read_map
      len_digAct_map_read_crt := hdig.len_digAct_map_read_crt
      read_cheap := hdig.read_cheap
      read_rebate := hdig.read_rebate
      vert_rank := hv.vert_rank
      rank_red := hv.rank_red
      red_mono := hv.red_mono
      red_cheap := hv.red_cheap
      sol_nil := hsol.sol_nil
      deg_sol := hsol.deg_sol
      module_sol := hsol.module_sol
      prefixClosed_sol := hsol.prefixClosed_sol
      sol_act := hsol.sol_act
      sol_gate := hsol.sol_gate
      comap_sol_block := hsol.comap_sol_block
      sol_anti := hsol.sol_anti
      sol_cons := hsol.sol_cons
      sol_shift := hsol.sol_shift
      len_sec_le := hprof.len_sec_le
      sec_growth := hprof.sec_growth
      cheap_top := hprof.cheap_top
      cheap_bot := hprof.cheap_bot
      small_map := hprof.small_map
      small_comap := hprof.small_comap
      deg_grade := hprof.deg_grade
      delay_good := hhn.delay_good
      opt_span := hhn.opt_span
      sp_hn := hhn.sp_hn
      stable_hn := hhn.stable_hn
      close_history := hhn.close_history
      exists_color := by
        intro q w m hw hm
        obtain ⟨c⟩ := hcol.exists_color q hw hm
        exact ⟨⟨c.proj, c.ortho, c.sum, c.rank, c.cheap, c.commute, c.shift, c.speed⟩⟩ }

end Conjectures.Bsd.ArenaTopClean
