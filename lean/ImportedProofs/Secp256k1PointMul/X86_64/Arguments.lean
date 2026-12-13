import ImportedProofs.Secp256k1PointMul.X86_64.DoubleCall
import ImportedProofs.Secp256k1PointMul.X86_64.AddCall

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (Event savedReg)
open Crypto.P256.ModPow.X86_64 (write_one_outside)
open Secp256k1PointAdd.X86_64 (Input)
open Crypto.X86_64.Linked (LinkedReplay)
open Secp256k1PointDouble (Valid)

theorem double_regs (s : Cpu) (live : s.ms = none) :
    execute doubleArguments s =
      { s with
        regs := (s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .rsp)
        rip := s.rip + 6#64 } := by
  simp only [doubleArguments, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_reg .q .rdi .rsp live, step_mov_reg_reg .q .rsi .rsp (by exact live)]
  have full (a : Val) : a &&& 0xffffffffffffffff#64 = a := BitVec.and_allOnes
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc, Cpu.getReg,
    Value.writeView, Value.trunc, Size.mask, full]

theorem add_regs (s : Cpu) (live : s.ms = none) :
    execute addArguments s =
      { s with
        regs := ((s.regs.set .rdi (s.regs.get .rsp + 96#64)).set .rsi (s.regs.get .rsp)).set
          .rdx (s.regs.get .rsp + 192#64)
        rip := s.rip + 16#64 } := by
  simp only [addArguments, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl, step_mov_reg_reg .q .rsi .rsp (by exact live),
    step_lea _ _ _ (by exact live) rfl]
  have full (a : Val) : a &&& 0xffffffffffffffff#64 = a := BitVec.and_allOnes
  simp (config := {decide := true}) [Ea.offset, Value.writeView, Value.trunc, Size.mask, full,
    Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc]

private theorem double_grants (s : Cpu) (a : Authority) : WrapperGrants a doubleArguments s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem add_grants (s : Cpu) (a : Authority) : WrapperGrants a addArguments s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem double_target {base : Val} (inv : Invocation base) : canonical (doubleBase base) = true :=
  canonical_image_start inv (.double .wrapper) (by decide +kernel)

private theorem add_target {base : Val} (inv : Invocation base) : canonical (addBase base) = true :=
  canonical_image_start inv (.add .wrapper) (by decide +kernel)

def callFrontEvents (args : List Instr) (jump : Instr) (s : Cpu) : List Event :=
  let t := execute args s
  wrapperEvents args s ++ [(t.rip, jump, [⟨true, t.regs.get .rsp - 8#64, 8⟩])]

private theorem double_front {base : Val} {inv : Invocation base} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x11e#64) (active : s.regs.get .rsp = coreSP inv.cpu) (shared : Shared inv s) :
    let args := execute doubleArguments s
    let child := step doubleJump args
    ∃ events, LinkedReplay (familyAt base) inv.authority s events child ∧ events.length = 3 ∧ events = callFrontEvents doubleArguments doubleJump s ∧
      CallEffect (doubleBase base) (base + 0x129#64) args child := by
  have regs := double_regs s live
  have argsLive : (execute doubleArguments s).ms = none := by rw [regs]; exact live
  have argsPC : (execute doubleArguments s).rip = base + 0x124#64 := by rw [regs]; simp only [site, BitVec.add_assoc]; rfl
  have argsSP : (execute doubleArguments s).regs.get .rsp = coreSP inv.cpu := by
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, active]
  have code := inv.code .wrapper
  have argsRun := fragment_replay double_arguments site (shared.image .wrapper) code
    (double_grants s inv.authority) argsLive
  have branchRun := call_replay argsPC (argsRun.keeps_code code (shared.image .wrapper)) code argsLive
    (by decide : doubleCall < 2 ^ 64) (by decide : doubleCall + 5 ≤ 502) double_call_decodes
    (push_slot inv argsSP)
  exact ⟨_, argsRun.append branchRun, by rw [List.length_append, wrapperEvents_length]; rfl, rfl, double_effect argsLive argsPC (double_target inv)⟩

private theorem add_front {base : Val} {inv : Invocation base} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x129#64) (active : s.regs.get .rsp = coreSP inv.cpu) (shared : Shared inv s) :
    let args := execute addArguments s
    let child := step addJump args
    ∃ events, LinkedReplay (familyAt base) inv.authority s events child ∧ events.length = 4 ∧ events = callFrontEvents addArguments addJump s ∧
      CallEffect (addBase base) (base + 0x13e#64) args child := by
  have regs := add_regs s live
  have argsLive : (execute addArguments s).ms = none := by rw [regs]; exact live
  have argsPC : (execute addArguments s).rip = base + 0x139#64 := by rw [regs]; simp only [site, BitVec.add_assoc]; rfl
  have argsSP : (execute addArguments s).regs.get .rsp = coreSP inv.cpu := by
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, active]
  have code := inv.code .wrapper
  have argsRun := fragment_replay add_arguments site (shared.image .wrapper) code
    (add_grants s inv.authority) argsLive
  have branchRun := call_replay argsPC (argsRun.keeps_code code (shared.image .wrapper)) code argsLive
    (by decide : addCall < 2 ^ 64) (by decide : addCall + 5 ≤ 502) add_call_decodes
    (push_slot inv argsSP)
  exact ⟨_, argsRun.append branchRun, by rw [List.length_append, wrapperEvents_length]; rfl, rfl, add_effect argsLive argsPC (add_target inv)⟩

structure Prepared {base : Val} (inv : Invocation base) (s t : Cpu) : Prop where
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : ∀ p, ¬(childLink inv.cpu).Contains p → t.mem.read p = s.mem.read p

private theorem saved_ne (i : Fin 6) :
    savedReg i ≠ .rsp ∧ savedReg i ≠ .rdi ∧ savedReg i ≠ .rsi ∧ savedReg i ≠ .rdx :=
  (by decide +kernel : ∀ i : Fin 6,
    savedReg i ≠ .rsp ∧ savedReg i ≠ .rdi ∧ savedReg i ≠ .rsi ∧ savedReg i ≠ .rdx) i

private theorem callMemory {base : Val} {inv : Invocation base} {s t orig : Cpu}
    {target ret : Val} (called : CallEffect target ret s t)
    (sWith : s.mem = orig.mem) (sp : s.regs.get .rsp = coreSP inv.cpu) :
    ∀ p, ¬(childLink inv.cpu).Contains p → t.mem.read p = orig.mem.read p := by
  intro p apart
  rw [called.memory, sWith, sp, ← child_link_base]
  exact write_one_outside orig.mem _ (childLink_valid inv.stackValid) (by decide : 8 ≤ 8) _ _ apart

private theorem dataAt {r : Region} (valid : r.Valid) (extent : r.bytes = 96)
    {m n : Mem} (same : ∀ p, r.Contains p → m.read p = n.read p) :
    ValueAt m r.base = ValueAt n r.base ∧
      ValueAt m (r.base + 32#64) = ValueAt n (r.base + 32#64) ∧
      ValueAt m (r.base + 64#64) = ValueAt n (r.base + 64#64) := by
  have eq0 := Secp256k1PointAdd.X86_64.read_value_agree valid 0 (by omega) same
  rw [BitVec.add_zero] at eq0
  exact ⟨eq0, Secp256k1PointAdd.X86_64.read_value_agree valid 32 (by omega) same,
    Secp256k1PointAdd.X86_64.read_value_agree valid 64 (by omega) same⟩

theorem Prepared.localData {base : Val} {inv : Invocation base} {s t : Cpu}
    (entry : Prepared inv s t) (slot : Local) :
    ValueAt t.mem (localRegion inv.cpu slot).base = ValueAt s.mem (localRegion inv.cpu slot).base ∧
      ValueAt t.mem ((localRegion inv.cpu slot).base + 32#64) =
        ValueAt s.mem ((localRegion inv.cpu slot).base + 32#64) ∧
      ValueAt t.mem ((localRegion inv.cpu slot).base + 64#64) =
        ValueAt s.mem ((localRegion inv.cpu slot).base + 64#64) := by
  apply dataAt (local_valid inv.stackValid slot) rfl
  exact fun p hit => entry.memory p fun onLink =>
    local_disjoint_link inv.stackValid slot p ⟨hit, onLink⟩

theorem Prepared.localPoint {base : Val} {inv : Invocation base} {s t : Cpu}
    (entry : Prepared inv s t) (slot : Local) :
    pointAt t.mem (localRegion inv.cpu slot).base = pointAt s.mem (localRegion inv.cpu slot).base := by
  obtain ⟨x, y, z⟩ := entry.localData slot
  unfold ValueAt at x y z
  unfold pointAt Secp256k1PointAdd.X86_64.pointAt
  rw [x, y, z]

theorem Prepared.localReduced {base : Val} {inv : Invocation base} {s t : Cpu}
    (entry : Prepared inv s t) (slot : Local) (red : Reduced s.mem (localRegion inv.cpu slot).base) :
    Reduced t.mem (localRegion inv.cpu slot).base := by
  obtain ⟨x, y, z⟩ := entry.localData slot
  exact ⟨x ▸ red.x, y ▸ red.y, z ▸ red.z⟩

theorem prepare_double {base : Val} {inv : Invocation base} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x11e#64) (active : s.regs.get .rsp = coreSP inv.cpu) (shared : Shared inv s)
    (red : Reduced s.mem (localRegion inv.cpu .accumulator).base)
    (valid : Valid (pointAt s.mem (localRegion inv.cpu .accumulator).base)) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority s events t ∧ events.length = 3 ∧ events = callFrontEvents doubleArguments doubleJump s ∧
      DoubleReady inv t ∧ Prepared inv s t := by
  let args := execute doubleArguments s
  let t := step doubleJump args
  obtain ⟨events, run, count, shape, called⟩ := double_front live site active shared
  have regs := double_regs s live
  have argsSP : args.regs.get .rsp = coreSP inv.cpu := by
    change (execute doubleArguments s).regs.get .rsp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, active]
  have argsMem : args.mem = s.mem := by
    change (execute doubleArguments s).mem = _
    rw [regs]
  have prepared : Prepared inv s t := by
    refine ⟨?_, callMemory called argsMem argsSP⟩
    intro i
    obtain ⟨sp, di, si, _⟩ := saved_ne i
    rw [called.retained _ sp]
    rw [regs, Regs.get_set_ne _ _ _ _ si.symm, Regs.get_set_ne _ _ _ _ di.symm]
  refine ⟨events, t, run, count, shape, ?_, prepared⟩
  refine ⟨called.pc, called.live, ?_, ?_, ?_, called.returned, prepared.localReduced _ red, ?_,
    shared.progress run⟩
  · exact called.rsp.trans ((congrArg (· - 8#64) argsSP).trans (child_link_base _).symm)
  · rw [called.retained _ (by decide), local_base]
    rw [regs]
    simpa only [Regs.get_set_same, Local.offset, Nat.sub_self, BitVec.add_zero] using active
  · rw [called.retained _ (by decide), local_base]
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, active]
  · rwa [prepared.localPoint]

theorem prepare_add {base : Val} {inv : Invocation base} {s : Cpu} (live : s.ms = none)
    (site : s.rip = base + 0x129#64) (active : s.regs.get .rsp = coreSP inv.cpu) (shared : Shared inv s)
    (red : ∀ i : Input, Reduced s.mem (localRegion inv.cpu (inputSlot i)).base)
    (valid : ∀ i : Input, Valid (pointAt s.mem (localRegion inv.cpu (inputSlot i)).base)) :
    ∃ events t, LinkedReplay (familyAt base) inv.authority s events t ∧ events.length = 4 ∧ events = callFrontEvents addArguments addJump s ∧
      AddReady inv t ∧ Prepared inv s t := by
  let args := execute addArguments s
  let t := step addJump args
  obtain ⟨events, run, count, shape, called⟩ := add_front live site active shared
  have regs := add_regs s live
  have argsSP : args.regs.get .rsp = coreSP inv.cpu := by
    change (execute addArguments s).regs.get .rsp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, active]
  have argsMem : args.mem = s.mem := by
    change (execute addArguments s).mem = _
    rw [regs]
  have prepared : Prepared inv s t := by
    refine ⟨?_, callMemory called argsMem argsSP⟩
    intro i
    obtain ⟨sp, di, si, dx⟩ := saved_ne i
    rw [called.retained _ sp]
    rw [regs, Regs.get_set_ne _ _ _ _ dx.symm, Regs.get_set_ne _ _ _ _ si.symm,
      Regs.get_set_ne _ _ _ _ di.symm]
  refine ⟨events, t, run, count, shape, ?_, prepared⟩
  refine ⟨called.pc, called.live, ?_, ?_, ?_, called.returned,
    fun i => prepared.localReduced _ (red i), ?_, shared.progress run⟩
  · exact called.rsp.trans ((congrArg (· - 8#64) argsSP).trans (child_link_base _).symm)
  · intro i
    rw [called.retained _ (by cases i <;> decide), local_base]
    rw [regs]
    cases i <;> simp (config := {decide := true}) [Input.register, inputSlot, Local.offset, Regs.get_set_ne, active]
  · rw [called.retained _ (by decide), local_base]
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, Local.offset, active]
  · intro i
    rw [prepared.localPoint]
    exact valid i

end Discv5.Imported.Secp256k1PointMul.X86_64
