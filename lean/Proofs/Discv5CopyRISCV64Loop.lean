import Proofs.Discv5CopyRISCV64Replay

namespace Discv5.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_commute)

attribute [local simp] read_put read_put_other

@[simp] private theorem patch_regs (s : Machine) (p : Address) (b : BitVec 8) :
    (patchRAM s p b).regs = s.regs := rfl

private theorem siteMember (i : Fin 8) : siteAt i ∈ sites :=
  List.getElem_mem (by exact i.isLt)

private def advance (s : Machine) (next : Address) : Machine :=
  put (put s .nextPC next) .PC next

private def writeRegister (s : Machine) (next : Address) (r : Register) (val : RegisterType r) :
    Machine := put (put (put s .nextPC next) r val) .PC next

private def writeMemory (s : Machine) (next physical : Address) (byte : BitVec 8) : Machine :=
  put (patchRAM (put s .nextPC next) physical byte) .PC next

private theorem advance_keeps (s : Machine) (next : Address) : Kept s (advance s next) :=
  (put_keeps _ .nextPC _ rfl).trans (put_keeps _ .PC _ rfl)

private theorem register_keeps (s : Machine) (next : Address) (r : Register) (val : RegisterType r)
    (allowed : WritableRegister r = true) : Kept s (writeRegister s next r val) :=
  (put_keeps _ .nextPC _ rfl).trans ((put_keeps _ r _ allowed).trans (put_keeps _ .PC _ rfl))

private theorem memory_keeps (s : Machine) (next physical : Address) (byte : BitVec 8) :
    Kept s (writeMemory s next physical byte) :=
  (put_keeps _ .nextPC _ rfl).trans ((write_keeps _ physical byte).trans (put_keeps _ .PC _ rfl))

private theorem branch_aligned (base : Address) (alignment : base.toNat % 4 = 0)
    (delta : Nat) (even : delta % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 delta) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private def jumpResult (s : Machine) (fall next : Address) : Machine :=
  put (put (put s .nextPC fall) .nextPC next) .PC next

private theorem jump_keeps (s : Machine) (fall next : Address) : Kept s (jumpResult s fall next) :=
  (put_keeps _ .nextPC _ rfl).trans ((put_keeps _ .nextPC _ rfl).trans (put_keeps _ .PC _ rfl))

private theorem stepFall {layout : Placement} {initial before middle after : Machine} {base : Address}
    {input output : Region} (env : LinuxBoundary layout initial ⟨base, 20⟩ input output)
    (stable : Kept initial before) (metadata : RAMFrame layout.ordinary initial before)
    (loaded : CodeLoaded layout base before)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 20 ≤ 2 ^ 64)
    (i : Fin 8) (pc fall next : Address)
    (location : pc = base + BitVec.ofNat 64 (siteAt i).offset)
    (atPC : before.regs.get? .PC = some pc)
    (target : fall = pc + BitVec.ofNat 64 (siteAt i).encoding.width)
    (execute : (executeScalar (siteAt i).scalar).run (put before .nextPC fall) =
      .ok (.Retire_Success ()) middle)
    (nextPC : middle.regs.get? .nextPC = some next)
    (afterState : after = put middle .PC next)
    (kept : Kept before after) :
    Retires base before [event base (pointer before) (sourcePointer before) i] after := by
  have retired := retire_site (siteMember i) pc next atPC (by rwa [← target]) nextPC
  rw [← afterState] at retired
  exact fetched_transition env stable metadata loaded align fit (siteMember i) (location ▸ atPC) retired kept

/-- Each tag is the post-state of one fetched, decoded and retired instruction. -/
inductive StatePath (base : Address) : Machine → List Access → List Machine → Machine → Prop where
  | stop (s : Machine) : StatePath base s [] [] s
  | more {s next t : Machine} {event : Access} {trace : List Access} {states : List Machine} :
    Retires base s [event] next → StatePath base next trace states t →
    StatePath base s (event :: trace) (next :: states) t

theorem StatePath.forget {base : Address} {s t : Machine} {observed : List Access} {states : List Machine}
    (path : StatePath base s observed states t) : Retires base s observed t := by
  induction path with
  | stop => exact .done _
  | more one _ rest => exact one.append rest

theorem StatePath.append {base : Address} {s m t : Machine} {le re : List Access} {ls rs : List Machine}
    (left : StatePath base s le ls m) (right : StatePath base m re rs t) :
    StatePath base s (le ++ re) (ls ++ rs) t := by
  induction left with
  | stop => exact right
  | more one _ ih => exact .more one (ih right)

def iterationPlan (layout : Placement) (s : Machine) (base dst src : Address) (i : Nat) :
    List Machine × Machine :=
  let byte := virtualMemory layout s src
  let q1 := advance s (base + 2#64)
  let q2 := writeRegister q1 (base + 6#64) .x5 (byte.zeroExtend 64)
  let q3 := writeMemory q2 (base + 10#64) (layout.physical dst) byte
  let q4 := writeRegister q3 (base + 12#64) .x10 (dst + 1#64)
  let q5 := writeRegister q4 (base + 14#64) .x11 (src + 1#64)
  let q6 := writeRegister q5 (base + 16#64) .x12 (BitVec.ofNat 64 i)
  let q7 := jumpResult q6 (base + 18#64) base
  ([q1, q2, q3, q4, q5, q6, q7], q7)

def returnPlan (s : Machine) (base linkAddr : Address) : List Machine × Machine :=
  let middle := jumpResult s (base + 2#64) (base + 18#64)
  let final := jumpResult middle (base + 20#64) linkAddr
  ([middle, final], final)

def loopPlan (layout : Placement) (base linkAddr : Address) :
    Nat → Machine → Address → Address → List Machine × Machine
  | 0, s, _, _ => returnPlan s base linkAddr
  | n + 1, s, dst, src =>
    let (before, mid) := iterationPlan layout s base dst src n
    let (after, done) := loopPlan layout base linkAddr n mid (dst + 1#64) (src + 1#64)
    (before ++ after, done)

set_option maxHeartbeats 1200000 in
theorem iteration_fetched {layout : Placement} {initial s : Machine} {base dst src : Address}
    {input output : Region} (env : LinuxBoundary layout initial ⟨base, 20⟩ input output)
    (stable : Kept initial s) (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 20 ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some base)
    (atDst : s.regs.get? .x10 = some dst) (atSrc : s.regs.get? .x11 = some src)
    (i : Nat) (bound : i + 1 < 2 ^ 64) (counter : s.regs.get? .x12 = some (BitVec.ofNat 64 (i + 1)))
    (owner : output.Contains dst) (loan : input.Contains src) :
    let (states, t) := iterationPlan layout s base dst src i
    StatePath base s (iterationTrace base dst src) states t ∧ Kept s t ∧ CodeLoaded layout base t ∧
      t.regs.get? .PC = some base ∧ t.regs.get? .x10 = some (dst + 1#64) ∧
      t.regs.get? .x11 = some (src + 1#64) ∧ t.regs.get? .x12 = some (BitVec.ofNat 64 i) ∧
      t.mem = (patchRAM s (layout.physical dst) (virtualMemory layout s src)).mem ∧
      RAMFrame layout.ordinary s t := by
  let byte := virtualMemory layout s src
  let q1 := advance s (base + 2#64)
  let q2 := writeRegister q1 (base + 6#64) .x5 (byte.zeroExtend 64)
  let q3 := writeMemory q2 (base + 10#64) (layout.physical dst) byte
  let q4 := writeRegister q3 (base + 12#64) .x10 (dst + 1#64)
  let q5 := writeRegister q4 (base + 14#64) .x11 (src + 1#64)
  let q6 := writeRegister q5 (base + 16#64) .x12 (BitVec.ofNat 64 i)
  let q7 := jumpResult q6 (base + 18#64) base
  have liveCount : BitVec.ofNat 64 (i + 1) ≠ 0#64 := by
    intro equal
    have natural := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at natural
    omega
  have pc1 : q1.regs.get? .PC = some (base + 2#64) := read_put _ _ _
  have pc2 : q2.regs.get? .PC = some (base + 6#64) := read_put _ _ _
  have pc3 : q3.regs.get? .PC = some (base + 10#64) := read_put _ _ _
  have pc4 : q4.regs.get? .PC = some (base + 12#64) := read_put _ _ _
  have pc5 : q5.regs.get? .PC = some (base + 14#64) := read_put _ _ _
  have pc6 : q6.regs.get? .PC = some (base + 16#64) := read_put _ _ _
  have keep1 : Kept s q1 := advance_keeps _ _
  have keep2 : Kept q1 q2 := register_keeps _ _ .x5 _ rfl
  have keep3 : Kept q2 q3 := memory_keeps _ _ _ _
  have keep4 : Kept q3 q4 := register_keeps _ _ .x10 _ rfl
  have keep5 : Kept q4 q5 := register_keeps _ _ .x11 _ rfl
  have keep6 : Kept q5 q6 := register_keeps _ _ .x12 _ rfl
  have keep7 : Kept q6 q7 := jump_keeps _ _ _
  have stable1 := stable.trans keep1
  have stable2 := stable1.trans keep2
  have stable3 := stable2.trans keep3
  have stable4 := stable3.trans keep4
  have stable5 := stable4.trans keep5
  have stable6 := stable5.trans keep6
  have writtenRAM : RAMFrame layout.ordinary s q3 := RAMFrame.insert (env.outputOrdinary dst owner) byte
  have afterRAM : RAMFrame layout.ordinary initial q3 := metadata.trans writtenRAM
  have loaded3 : CodeLoaded layout base q3 :=
    patch_keeps_code (s := s) loaded fit env.disjoint owner byte
  have step1 : Retires base s [event base dst src 0] q1 := by
    change Retires base s [event base (pointer s) (sourcePointer s) 0] q1
    apply stepFall env stable metadata loaded align fit 0 base (base + 2#64) (base + 2#64)
      (by simp [siteAt, sites]) pc rfl _ (read_put _ _ _) rfl keep1
    let s' := put s .nextPC (base + 2#64)
    have ctr : s'.regs.get? .x12 = some (BitVec.ofNat 64 (i + 1)) := by
      simpa (disch := decide) [s'] using counter
    have pc' : s'.regs.get? .PC = some base := by simpa (disch := decide) [s'] using pc
    have ready : Kept initial s' := stable.trans (put_keeps s .nextPC _ rfl)
    have taken := run_branch s' _ _ pc' ctr (branch_aligned base align 18 (by decide)) (env.profile s' ready).1
    rwa [if_neg liveCount] at taken
  have step2 : Retires base q1 [event base dst src 1] q2 := by
    have sourceKnown : sourcePointer q1 = src := by
      simp (disch := decide) [sourcePointer, q1, advance, atSrc]
    rw [← sourceKnown]
    change Retires base q1 [event base (pointer q1) (sourcePointer q1) 1] q2
    apply stepFall (middle := put (put q1 .nextPC (base + 6#64)) .x5 (byte.zeroExtend 64))
      env stable1 metadata loaded align fit 1 (base + 2#64) (base + 6#64) (base + 6#64)
      rfl pc1 (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl keep2
    let s' := put q1 .nextPC (base + 6#64)
    have ready := stable1.trans (put_keeps q1 .nextPC (base + 6#64) rfl)
    have known : s'.regs.get? .x11 = some src := by
      simpa (disch := decide) [s', q1, advance] using atSrc
    obtain ⟨status, mode, atStatus, mp, satp⟩ := env.dataProfile s' ready metadata
    have user := (ready.protectedRegisters .cur_privilege rfl).trans env.user
    have ram : OrdinaryRead (codeView layout s') s' src 1 (.Load .Data) :=
      (env.inputRAM s' ready metadata src loan).ordinary
    change (execute_LOAD 0 (.Regidx 11) (.Regidx 5) true 1).run s' =
      .ok (.Retire_Success ()) (put s' .x5 (byte.zeroExtend 64))
    have effect := run_load_byte (mapping := codeView layout s') (s := s') (address := src)
      (status := status) mode known (env.addressUnmasked s' ready metadata src loan) atStatus mp user satp ram
    exact effect
  have step3 : Retires base q2 [event base dst src 2] q3 := by
    have destKnown : pointer q2 = dst := by
      simp (disch := decide) [pointer, q2, q1, writeRegister, advance, atDst]
    rw [← destKnown]
    change Retires base q2 [event base (pointer q2) (sourcePointer q2) 2] q3
    apply stepFall env stable2 metadata loaded align fit 2 (base + 6#64) (base + 10#64) (base + 10#64)
      rfl pc2 (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl keep3
    let s' := put q2 .nextPC (base + 10#64)
    have ready := stable2.trans (put_keeps q2 .nextPC (base + 10#64) rfl)
    have destReg : s'.regs.get? .x10 = some dst := by
      simpa (disch := decide) [s', q2, q1, writeRegister, advance] using atDst
    have valueReg : s'.regs.get? .x5 = some (byte.zeroExtend 64) := by
      simp (disch := decide) [s', q2, writeRegister]
    have effect := run_store_byte (env.storeRAM s' ready metadata dst owner) destReg valueReg
    have lo : (byte.zeroExtend 64).truncate 8 = byte := by apply BitVec.eq_of_toNat_eq; simp
    rwa [lo] at effect
  have step4 : Retires base q3 [event base dst src 3] q4 := by
    change Retires base q3 [event base (pointer q3) (sourcePointer q3) 3] q4
    apply stepFall env stable3 afterRAM loaded3 align fit 3 (base + 10#64) (base + 12#64) (base + 12#64)
      rfl pc3 (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl keep4
    apply run_inc
    simpa (disch := decide) [q3, q2, q1, writeMemory, writeRegister, advance] using atDst
  have step5 : Retires base q4 [event base dst src 4] q5 := by
    change Retires base q4 [event base (pointer q4) (sourcePointer q4) 4] q5
    apply stepFall env stable4 afterRAM loaded3 align fit 4 (base + 12#64) (base + 14#64) (base + 14#64)
      rfl pc4 (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl keep5
    apply run_src_inc
    simpa (disch := decide) [q4, q3, q2, q1, writeMemory, writeRegister, advance] using atSrc
  have step6 : Retires base q5 [event base dst src 5] q6 := by
    change Retires base q5 [event base (pointer q5) (sourcePointer q5) 5] q6
    apply stepFall env stable5 afterRAM loaded3 align fit 5 (base + 14#64) (base + 16#64) (base + 16#64)
      rfl pc5 (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl keep6
    let s' := put q5 .nextPC (base + 16#64)
    have reg : s'.regs.get? .x12 = some (BitVec.ofNat 64 (i + 1)) := by
      simpa (disch := decide) [s', q5, q4, q3, q2, q1, writeMemory, writeRegister, advance] using counter
    have effect := run_dec s' _ reg
    rwa [BitVec.ofNat_add, BitVec.add_sub_cancel] at effect
  have step7 : Retires base q6 [event base dst src 6] q7 := by
    change Retires base q6 [event base (pointer q6) (sourcePointer q6) 6] q7
    apply stepFall env stable6 afterRAM loaded3 align fit 6 (base + 16#64) (base + 18#64) base
      rfl pc6 (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl keep7
    let s' := put q6 .nextPC (base + 18#64)
    have ready := stable6.trans (put_keeps q6 .nextPC (base + 18#64) rfl)
    have dest : base + 16#64 - 16#64 = base := BitVec.add_sub_cancel _ _
    have access : Sail.BitVec.access (base + 16#64 - 16#64) 0 = 0#1 := by
      rw [dest]
      exact halfword_aligned_of_toNat base (by omega)
    have effect := run_jump_back_16 s' (base + 16#64) (base + 18#64)
      (by simpa (disch := decide) [s'] using pc6) (read_put _ _ _) access (env.profile s' ready).1
    rwa [dest] at effect
  refine ⟨.more step1 (.more step2 (.more step3 (.more step4 (.more step5 (.more step6 (.more step7 (.stop _))))))),
    keep1.trans (keep2.trans (keep3.trans (keep4.trans (keep5.trans (keep6.trans keep7))))),
    loaded3, read_put _ _ _, ?_, ?_, ?_, rfl, writtenRAM⟩
  all_goals simp (disch := decide) [jumpResult, writeRegister, writeMemory, advance]

private theorem return_fetched {layout : Placement} {initial s : Machine} {base linkAddr : Address}
    {input output : Region} (env : LinuxBoundary layout initial ⟨base, 20⟩ input output)
    (stable : Kept initial s) (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 20 ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some base)
    (counter : s.regs.get? .x12 = some 0#64)
    (ret : s.regs.get? .x1 = some linkAddr)
    (linkAlign : Sail.BitVec.access linkAddr 0 = 0#1) :
    let (states, t) := returnPlan s base linkAddr
    StatePath base s (returnTrace base) states t ∧ Kept s t ∧ t.regs.get? .PC = some linkAddr ∧ t.mem = s.mem ∧ t.regs.get? .x10 = s.regs.get? .x10 := by
  let middle := jumpResult s (base + 2#64) (base + 18#64)
  let final := jumpResult middle (base + 20#64) linkAddr
  have kept1 : Kept s middle := jump_keeps _ _ _
  have kept2 : Kept middle final := jump_keeps _ _ _
  have step1 : Retires base s [event base 0 0 0] middle := by
    apply stepFall env stable metadata loaded align fit 0 base (base + 2#64) (base + 18#64)
      (by simp [siteAt, sites]) pc rfl _ (read_put _ _ _) rfl kept1
    let prep := put s .nextPC (base + 2#64)
    have atPc : prep.regs.get? .PC = some base := by simpa (disch := decide) [prep] using pc
    have count0 : prep.regs.get? .x12 = some 0#64 := by simpa (disch := decide) [prep] using counter
    have guard := branch_aligned base align 18 (by decide)
    have h := run_branch prep _ 0#64 atPc count0 guard
      (env.profile prep (stable.trans (put_keeps s .nextPC _ rfl))).1
    exact h
  have step2 : Retires base middle [event base 0 0 7] final := by
    apply stepFall env (stable.trans kept1) metadata loaded align fit 7 (base + 18#64) (base + 20#64) linkAddr
      rfl (read_put _ _ _) (by rw [BitVec.add_assoc]; rfl) _ (read_put _ _ _) rfl kept2
    let prep := put middle .nextPC (base + 20#64)
    have profile := env.profile prep (stable.trans (kept1.trans (put_keeps middle .nextPC _ rfl)))
    have atLink : prep.regs.get? .x1 = some linkAddr := by simpa (disch := decide) [prep, middle, jumpResult] using ret
    exact run_link_return prep linkAddr (base + 20#64) atLink (read_put _ _ _) linkAlign profile.1 profile.2
  exact ⟨.more step1 (.more step2 (.stop _)), kept1.trans kept2, read_put _ _ _, rfl, by simp (disch := decide) [jumpResult]⟩

private theorem outputMemory_eq_mem (layout : Placement) (a b : Machine) (p : Address)
    (bytes : List (BitVec 8)) (same : a.mem = b.mem) :
    (outputMemory layout a p bytes).mem = (outputMemory layout b p bytes).mem := by
  induction bytes generalizing a b p with
  | nil => exact same
  | cons byte rest ih =>
    apply ih
    simp [patchRAM, same]

private theorem tail_span {r : Region} {p : Address} {n : Nat}
    (span : Span r p (n + 1)) : Span r (p + 1#64) n := by
  intro j valid
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  exact span (1 + j) (by omega)

private theorem input_kept {layout : Placement} {s t : Machine} {src physical : Address}
    {n : Nat} {byte : BitVec 8}
    (same : t.mem = (patchRAM s physical byte).mem)
    (apart : ∀ i < n, layout.physical (src + BitVec.ofNat 64 i) ≠ physical) :
    inputBytes layout t n src = inputBytes layout s n src := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    have headApart : layout.physical src ≠ physical := by simpa using apart 0 (by omega)
    have head : virtualMemory layout t src = virtualMemory layout s src := by
      have diff : (layout.physical src).toNat ≠ physical.toNat :=
        fun h => headApart (BitVec.eq_of_toNat_eq h)
      simp [virtualMemory, same, patchRAM, Std.ExtHashMap.getElem?_insert, Ne.symm diff]
    have tail (i : Nat) (inside : i < n) :
        layout.physical (src + 1#64 + BitVec.ofNat 64 i) ≠ physical := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apart (1 + i) (by omega)
    simp only [inputBytes, head, ih tail]

theorem loop_fetched {layout : Placement} {initial s : Machine} {base dst src linkAddr : Address}
    {input output : Region} (env : LinuxBoundary layout initial ⟨base, 20⟩ input output)
    (stable : Kept initial s) (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 20 ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some base)
    (atDst : s.regs.get? .x10 = some dst) (atSrc : s.regs.get? .x11 = some src)
    (ret : s.regs.get? .x1 = some linkAddr) (linkAlign : Sail.BitVec.access linkAddr 0 = 0#1)
    (n : Nat) (bound : n < 2 ^ 64) (counter : s.regs.get? .x12 = some (BitVec.ofNat 64 n))
    (granted : Span output dst n) (readable : Span input src n) :
    let (states, t) := loopPlan layout base linkAddr n s dst src
    StatePath base s (publicTrace base n dst src) states t ∧ Kept s t ∧
      t.regs.get? .PC = some linkAddr ∧
      t.mem = (outputMemory layout s dst (inputBytes layout s n src)).mem ∧
      t.regs.get? .x10 = some (dst + BitVec.ofNat 64 n) ∧ RAMFrame layout.ordinary s t := by
  induction n generalizing s dst src with
  | zero =>
    obtain ⟨path, kept, returned, mem, ptr⟩ := return_fetched env stable metadata loaded align fit pc counter ret linkAlign
    exact ⟨path, kept, returned, mem, by simpa using ptr.trans atDst, RAMFrame.same mem⟩
  | succ n ih =>
    have owner : output.Contains dst := by simpa using granted 0 (by omega)
    have loan : input.Contains src := by simpa using readable 0 (by omega)
    let mid := (iterationPlan layout s base dst src n).2
    obtain ⟨first, kept, code, pc', dst', src', counter', stored, midFrame⟩ :=
      iteration_fetched env stable metadata loaded align fit pc atDst atSrc n bound counter owner loan
    have ret' : mid.regs.get? .x1 = some linkAddr := (kept.protectedRegisters .x1 rfl).trans ret
    have remaining := tail_span granted
    have nextSource := tail_span readable
    obtain ⟨rest, frame, returned, mem, dstFinal, finalFrame⟩ :=
      ih (stable.trans kept) (metadata.trans midFrame) code pc' dst' src' ret' (by omega) counter' remaining nextSource
    have bytes : inputBytes layout mid n (src + 1#64) = inputBytes layout s n (src + 1#64) :=
      input_kept stored (fun i hi => env.buffersDisjoint _ _ (nextSource i hi) owner)
    change (loopPlan layout base linkAddr n mid (dst + 1#64) (src + 1#64)).2.mem =
      (outputMemory layout mid (dst + 1#64) (inputBytes layout mid n (src + 1#64))).mem at mem
    rw [bytes] at mem
    refine ⟨first.append rest, kept.trans frame, returned, mem.trans ?_, ?_, midFrame.trans finalFrame⟩
    · exact outputMemory_eq_mem layout mid (patchRAM s (layout.physical dst) (virtualMemory layout s src))
        (dst + 1#64) (inputBytes layout s n (src + 1#64)) stored
    · rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1] at dstFinal
      exact dstFinal

private theorem advance_patch (s : Machine) (next a : Address) (b : BitVec 8) :
    advance (patchRAM s a b) next = patchRAM (advance s next) a b := rfl

private theorem reg_patch (s : Machine) (next a : Address) (r : Register)
    (val : RegisterType r) (b : BitVec 8) :
    writeRegister (patchRAM s a b) next r val = patchRAM (writeRegister s next r val) a b := rfl

private theorem jump_patch (s : Machine) (fall next a : Address) (b : BitVec 8) :
    jumpResult (patchRAM s a b) fall next = patchRAM (jumpResult s fall next) a b := rfl

private theorem write_patch (s : Machine) (next physical a : Address) (byte b : BitVec 8)
    (apart : a ≠ physical) :
    writeMemory (patchRAM s a b) next physical byte =
      patchRAM (writeMemory s next physical byte) a b := by
  unfold writeMemory
  have move (m : Machine) (r : Register) (v : RegisterType r) :
      put (patchRAM m a b) r v = patchRAM (put m r v) a b := rfl
  rw [move, patchRAM_commute _ _ _ _ _ apart, move]

def patchPlan (plan : List Machine × Machine) (a : Address) (b : BitVec 8) :
    List Machine × Machine :=
  (plan.1.map (fun s => patchRAM s a b), patchRAM plan.2 a b)

private theorem iteration_plan_patch (layout : Placement) (s : Machine)
    (base dst src a : Address) (byte : BitVec 8) (i : Nat)
    (apartDst : a ≠ layout.physical dst) (apartSrc : a ≠ layout.physical src) :
    iterationPlan layout (patchRAM s a byte) base dst src i =
      patchPlan (iterationPlan layout s base dst src i) a byte := by
  have unchanged : virtualMemory layout (patchRAM s a byte) src = virtualMemory layout s src := by
    have diff : a.toNat ≠ (layout.physical src).toNat := fun e => apartSrc (BitVec.eq_of_toNat_eq e)
    simp [virtualMemory, patchRAM, Std.ExtHashMap.getElem?_insert, diff]
  simp only [iterationPlan, unchanged, patchPlan, advance_patch, reg_patch, jump_patch,
    write_patch _ _ _ _ _ _ apartDst, List.map_cons, List.map_nil]

theorem loop_plan_patch (layout : Placement) (base linkAddr dst src a : Address)
    (n : Nat) (s : Machine) (b : BitVec 8)
    (apartDst : ∀ i, i < n → a ≠ layout.physical (dst + BitVec.ofNat 64 i))
    (apartSrc : ∀ i, i < n → a ≠ layout.physical (src + BitVec.ofNat 64 i)) :
    loopPlan layout base linkAddr n (patchRAM s a b) dst src =
      patchPlan (loopPlan layout base linkAddr n s dst src) a b := by
  induction n generalizing s dst src with
  | zero => simp only [loopPlan, returnPlan, patchPlan, jump_patch, List.map_cons, List.map_nil]
  | succ n ih =>
    have headDst : a ≠ layout.physical dst := by simpa using apartDst 0 (by omega)
    have headSrc : a ≠ layout.physical src := by simpa using apartSrc 0 (by omega)
    have tailDst (i : Nat) (h : i < n) : a ≠ layout.physical (dst + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apartDst (1 + i) (by omega)
    have tailSrc (i : Nat) (h : i < n) : a ≠ layout.physical (src + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apartSrc (1 + i) (by omega)
    simp only [loopPlan, iteration_plan_patch _ _ _ _ _ _ _ _ headDst headSrc,
      patchPlan, ih _ _ _ tailDst tailSrc, List.map_append]

theorem publicTrace_length (base dst src : Address) (n : Nat) :
    (publicTrace base n dst src).length = 7 * n + 2 := by
  induction n generalizing dst src with
  | zero => rfl
  | succ n ih =>
    simp only [publicTrace, List.length_append, ih]
    change 7 + (7 * n + 2) = 7 * (n + 1) + 2
    omega

end Discv5.Copy.RISCV64
