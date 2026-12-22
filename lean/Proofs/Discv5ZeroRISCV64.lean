import Models.Discv5ZeroRISCV64
import Proofs.RISCV64LinkedFetch
import Proofs.Discv5StoreBERISCV64Replay

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)
open Discv5.StoreBE.RISCV64 (Placement codeView executeLeaf executeScalar retireDecoded run_inc
  OrdinaryByteWrite patchRAM registerByteWrite)

theorem image_bytes : sites.flatMap (·.encoding.bytes) = image := by
  decide +kernel

theorem siteMember (i : Fin 6) : siteAt i ∈ sites := List.getElem_mem (by exact i.isLt)

theorem geometry {site : Site} (member : site ∈ sites) : ValidSite image executableExtent site := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ValidSite <;> decide +kernel

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

private theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_site {s after : Machine} {site : Site} (member : site ∈ sites)
    (pc next : Address) (atPC : s.regs.get? .PC = some pc)
    (execute : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put after .PC next) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, scalar_of_site member, execute,
    run_tick after next atNext, run_pure]

@[refl] theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r unchanged => (bc.regs r unchanged).trans (ab.regs r unchanged), bc.tags.trans ab.tags,
    bc.effects.trans ab.effects, bc.counter.trans ab.counter, bc.choice.trans ab.choice⟩

theorem put_keeps (m : Machine) (r : Register) (v : RegisterType r)
    (allowed : WritableRegister r = true) : Kept m (put m r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro q unchanged
  apply read_put_other
  intro eq
  subst q
  simp [allowed] at unchanged

theorem write_keeps (m : Machine) (physical : Address) (byte : BitVec 8) :
    Kept m (patchRAM m physical byte) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem run_branch (s : Machine) (pc n : Address)
    (atPC : s.regs.get? .PC = some pc) (counter : s.regs.get? .x11 = some n)
    (aligned : Sail.BitVec.access (pc + 12#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 12 (.Regidx 0) (.Regidx 11) .BEQ).run s =
      .ok (.Retire_Success ()) (if n = 0#64 then put s .nextPC (pc + 12#64) else s) := by
  have read : (rX_bits (.Regidx 11#5)).run s = .ok n s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 n counter]
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have target : (sign_extend (m := 64) (12#13)) = 12#64 := rfl
  by_cases take : n = 0#64
  <;> simp [execute_BTYPE, run_read s .PC pc atPC, read, zero,
      target, RETIRE_SUCCESS, take, permit_jump s _ aligned compressed]

theorem run_decrement (s : Machine) (a : Address) (known : s.regs.get? .x11 = some a) :
    (execute_ITYPE 4095 (.Regidx 11) (.Regidx 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 (a - 1#64)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem run_store_zero {s : Machine} {address physical : Address}
    (ram : OrdinaryByteWrite s address physical) (ptr : s.regs.get? .x10 = some address) :
    (execute_STORE 0 (.Regidx 0) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical 0#8) := by
  have read : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have writes := registerByteWrite ram ptr 0#8
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read, imm]
  erw [show (Sail.BitVec.extractLsb 0#64 7 0).setWidth 8 = 0#8 by decide +kernel, writes]
  rfl

theorem run_jump_back (s : Machine) (pc next : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc - 10#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 2097142 (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc - 10#64)) := by
  have sign : (sign_extend (m := 64) (2097142 : BitVec 21)) = -(10#64) := by decide +kernel
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    ← BitVec.sub_eq_add_neg, permit_jump s _ aligned compressed, zeroWrite]

theorem fetched_transition {layout : Placement} {initial s after : Machine} {base continuation : Address}
    {ordinary : Address → Prop}
    (env : LinuxBoundary layout ordinary initial base) (stable : Kept initial s)
    (ram : RAMFrame ordinary initial s)
    (loaded : CodeLoaded layout s base) (align : base.toNat % 4 = 0)
    (valid : (code base).Valid) {site : Site} (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (internal : s.regs.get? .PC ≠ some continuation)
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true after)
    (kept : Kept s after) :
    Retires base continuation s [observe base (Discv5.StoreBE.RISCV64.pointer s) site] after :=
  .next site member pc internal
    (fetch_site_aligned (mapping := codeView layout s) (image := image)
      valid align loaded (env.profile s stable).1
      (fun a w width aligned cover => (env.fetchRAM s stable ram a w width aligned cover).ordinary) (geometry member) pc)
    (decoded_with_extensions s (env.profile s stable).1 (env.profile s stable).2 member) retired kept (.done _)

end Discv5.Zero.RISCV64
