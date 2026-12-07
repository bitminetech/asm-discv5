import Proofs.Discv5StoreBERISCV64Replay

namespace Discv5.StoreBE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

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
    {output : Region} (env : LinuxBoundary layout initial ⟨base, 24⟩ output)
    (stable : Kept initial before) (metadata : RAMFrame layout.ordinary initial before)
    (loaded : CodeLoaded layout base before)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 24 ≤ 2 ^ 64)
    (i : Fin 8) (pc fall next : Address)
    (location : pc = base + BitVec.ofNat 64 (siteAt i).offset)
    (atPC : before.regs.get? .PC = some pc)
    (target : fall = pc + BitVec.ofNat 64 (siteAt i).encoding.width)
    (execute : (executeScalar (siteAt i).scalar).run (put before .nextPC fall) =
      .ok (.Retire_Success ()) middle)
    (nextPC : middle.regs.get? .nextPC = some next)
    (afterState : after = put middle .PC next)
    (kept : Kept before after) :
    Retires base before [event base (pointer before) i] after := by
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

/-- Symbolic state sequence for the already-audited native loop body. -/
def iterationPlan (layout : Placement) (s : Machine) (base ptr value : Address) (i : Nat) :
    List Machine × Machine :=
  let byteWord := value >>> ((bitCount i).toNat % 64)
  let q1 := advance s (base + 8#64)
  let q2 := writeRegister q1 (base + 10#64) .x5 (bitCount i)
  let q3 := writeRegister q2 (base + 14#64) .x6 byteWord
  let q4 := writeMemory q3 (base + 18#64) (layout.physical ptr) (byteAt value i)
  let q5 := writeRegister q4 (base + 20#64) .x10 (ptr + 1#64)
  let q6 := jumpResult q5 (base + 22#64) (base + 4#64)
  ([q1, q2, q3, q4, q5, q6], q6)

def returnPlan (s : Machine) (base linkAddr : Address) : List Machine × Machine :=
  let middle := jumpResult s (base + 8#64) (base + 22#64)
  let final := jumpResult middle (base + 24#64) linkAddr
  ([middle, final], final)

def loopPlan (layout : Placement) (base value linkAddr : Address) :
    Nat → Machine → Address → List Machine × Machine
  | 0, s, _ => returnPlan s base linkAddr
  | n + 1, s, ptr =>
    let (before, mid) := iterationPlan layout s base ptr value n
    let (after, done) := loopPlan layout base value linkAddr n mid (ptr + 1#64)
    (before ++ after, done)

def callPlan (layout : Placement) (base ptr value linkAddr : Address) (n : Nat) (s : Machine) :
    List Machine × Machine :=
  let initialized := writeRegister s (base + 4#64) .x5 (bitCount n)
  let (states, t) := loopPlan layout base value linkAddr n initialized ptr
  (initialized :: states, t)

/-- A nonzero loop head retires six instructions and writes the next byte. -/
theorem iteration_fetched {layout : Placement} {initial s : Machine} {base ptr value : Address}
    {output : Region} (env : LinuxBoundary layout initial ⟨base, 24⟩ output)
    (stable : Kept initial s) (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 24 ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some (base + 4#64))
    (atPtr : s.regs.get? .x10 = some ptr) (input : s.regs.get? .x11 = some value)
    (i : Nat) (bound : i < 8) (counter : s.regs.get? .x5 = some (bitCount (i + 1)))
    (owner : output.Contains ptr) :
    let (states, t) := iterationPlan layout s base ptr value i
    StatePath base s (iterationTrace base ptr) states t ∧ Kept s t ∧ CodeLoaded layout base t ∧
      t.regs.get? .PC = some (base + 4#64) ∧ t.regs.get? .x10 = some (ptr + 1#64) ∧
      t.regs.get? .x11 = some value ∧ t.regs.get? .x5 = some (bitCount i) ∧
      t.mem = (patchRAM s (layout.physical ptr) (byteAt value i)).mem := by
  let byteWord := value >>> ((bitCount i).toNat % 64)
  let q1 := advance s (base + 8#64)
  let q2 := writeRegister q1 (base + 10#64) .x5 (bitCount i)
  let q3 := writeRegister q2 (base + 14#64) .x6 byteWord
  let q4 := writeMemory q3 (base + 18#64) (layout.physical ptr) (byteAt value i)
  let q5 := writeRegister q4 (base + 20#64) .x10 (ptr + 1#64)
  let q6 := jumpResult q5 (base + 22#64) (base + 4#64)
  have liveCount : bitCount (i + 1) ≠ 0#64 := by
    exact fun zero => (Nat.succ_ne_zero _) ((count_zero_iff _ (by omega)).mp zero)
  have pc1 : q1.regs.get? .PC = some (base + 8#64) := read_put _ _ _
  have pc2 : q2.regs.get? .PC = some (base + 10#64) := read_put _ _ _
  have pc3 : q3.regs.get? .PC = some (base + 14#64) := read_put _ _ _
  have pc4 : q4.regs.get? .PC = some (base + 18#64) := read_put _ _ _
  have pc5 : q5.regs.get? .PC = some (base + 20#64) := read_put _ _ _
  have keep1 : Kept s q1 := advance_keeps _ _
  have keep2 : Kept q1 q2 := register_keeps _ _ .x5 _ rfl
  have keep3 : Kept q2 q3 := register_keeps _ _ .x6 _ rfl
  have keep4 : Kept q3 q4 := memory_keeps _ _ _ _
  have keep5 : Kept q4 q5 := register_keeps _ _ .x10 _ rfl
  have keep6 : Kept q5 q6 := jump_keeps _ _ _
  have stable1 := stable.trans keep1
  have stable2 := stable1.trans keep2
  have stable3 := stable2.trans keep3
  have stable4 := stable3.trans keep4
  have stable5 := stable4.trans keep5
  have saved : RAMFrame layout.ordinary initial q4 :=
    metadata.trans (RAMFrame.insert (env.outputOrdinary ptr owner) (byteAt value i))
  have loaded4 : CodeLoaded layout base q4 :=
    patch_keeps_code (s := s) loaded fit env.disjoint owner (byteAt value i)
  have step1 : Retires base s [event base (pointer s) 1] q1 := by
    apply stepFall env stable metadata loaded align fit 1 (base + 4#64) (base + 8#64) (base + 8#64)
      rfl pc (by rw [BitVec.add_assoc]; rfl) _ (read_put _ _ _) rfl keep1
    let s' := put s .nextPC (base + 8#64)
    have ctr : s'.regs.get? .x5 = some (bitCount (i + 1)) := by simpa (disch := decide) [s'] using counter
    have pc' : s'.regs.get? .PC = some (base + 4#64) := by simpa (disch := decide) [s'] using pc
    have ready : Kept initial s' := stable.trans (put_keeps s .nextPC _ rfl)
    have target : Sail.BitVec.access (base + 4#64 + 18#64) 0 = 0#1 := by
      rw [BitVec.add_assoc]
      exact branch_aligned base align 22 (by decide)
    have taken := run_branch s' _ _ pc' ctr target (env.profile s' ready).1
    rw [if_neg liveCount] at taken
    exact taken
  have step2 : Retires base q1 [event base (pointer q1) 2] q2 := by
    apply stepFall env stable1 metadata loaded align fit 2 (base + 8#64) (base + 10#64) (base + 10#64)
      rfl pc1 (by rw [BitVec.add_assoc]; rfl) _
      (by simp (disch := decide)) rfl keep2
    have reg : (put q1 .nextPC (base + 10#64)).regs.get? .x5 = some (bitCount (i + 1)) := by
      simpa (disch := decide) [q1, advance] using counter
    have effect := run_dec (put q1 .nextPC (base + 10#64)) _ reg
    rw [show (8#64) = (8 : BitVec 64) from rfl, decrement_count] at effect
    exact effect
  have step3 : Retires base q2 [event base (pointer q2) 3] q3 := by
    apply stepFall env stable2 metadata loaded align fit 3 (base + 10#64) (base + 14#64) (base + 14#64)
      rfl pc2 (by rw [BitVec.add_assoc]; rfl) _
      (by simp (disch := decide)) rfl keep3
    apply run_srl
    · simp (disch := decide) [q2, writeRegister]
    · simpa (disch := decide) [q2, q1, writeRegister, advance] using input
  have step4 : Retires base q3 [event base (pointer q3) 4] q4 := by
    apply stepFall env stable3 metadata loaded align fit 4 (base + 14#64) (base + 18#64) (base + 18#64)
      rfl pc3 (by rw [BitVec.add_assoc]; rfl) _
      (by simp (disch := decide)) rfl keep4
    let s' := put q3 .nextPC (base + 18#64)
    have ready := stable3.trans (put_keeps q3 .nextPC (base + 18#64) rfl)
    have reg : s'.regs.get? .x10 = some ptr := by
      simpa (disch := decide) [s', q3, q2, q1, writeRegister, advance] using atPtr
    have src : s'.regs.get? .x6 = some byteWord := by simp (disch := decide) [s', q3, writeRegister]
    have effect := run_store_byte (env.storeRAM s' ready metadata ptr owner) reg src
    have byte : byteWord.truncate 8 = byteAt value i := shifted_byte value i bound
    rw [byte] at effect
    exact effect
  have step5 : Retires base q4 [event base (pointer q4) 5] q5 := by
    apply stepFall env stable4 saved loaded4 align fit 5 (base + 18#64) (base + 20#64) (base + 20#64)
      rfl pc4 (by rw [BitVec.add_assoc]; rfl) _
      (by simp (disch := decide)) rfl keep5
    apply run_inc
    simpa (disch := decide) [q4, q3, q2, q1, writeMemory, patchRAM, writeRegister, advance] using atPtr
  have step6 : Retires base q5 [event base (pointer q5) 6] q6 := by
    apply stepFall env stable5 saved loaded4 align fit 6 (base + 20#64) (base + 22#64) (base + 4#64)
      rfl pc5 (by rw [BitVec.add_assoc]; rfl) _
      (by simp (disch := decide)) rfl keep6
    let s' := put q5 .nextPC (base + 22#64)
    have ready := stable5.trans (put_keeps q5 .nextPC (base + 22#64) rfl)
    have dest : base + 20#64 - 16#64 = base + 4#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have access : Sail.BitVec.access (base + 20#64 - 16#64) 0 = 0#1 := by
      rw [dest]
      exact branch_aligned base align 4 (by decide)
    have endStep := run_jump_back_16 s' (base + 20#64) (base + 22#64)
      (by simpa (disch := decide) [s'] using pc5) (read_put _ _ _) access (env.profile s' ready).1
    rw [dest] at endStep
    exact endStep
  have samePtr : pointer q3 = ptr := by
    simp (disch := decide) [pointer, q3, q2, q1, writeRegister, advance, atPtr]
  have noData (k : Fin 8) (notStore : k ≠ 4) (a b : Address) :
      event base a k = event base b k := by
    have kinds : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨
        k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 := by omega
    obtain ⟨k, valid⟩ := k
    simp only at kinds
    rcases kinds with h | h | h | h | h | h | h | h <;> subst k
    all_goals first | exact False.elim (notStore (Fin.ext rfl)) | rfl
  rw [noData 1 (by decide) _ ptr] at step1
  rw [noData 2 (by decide) _ ptr] at step2
  rw [noData 3 (by decide) _ ptr] at step3
  rw [samePtr] at step4
  rw [noData 5 (by decide) _ ptr] at step5
  rw [noData 6 (by decide) _ ptr] at step6
  refine ⟨.more step1 (.more step2 (.more step3 (.more step4 (.more step5 (.more step6 (.stop _)))))),
    keep1.trans (keep2.trans (keep3.trans (keep4.trans (keep5.trans keep6)))),
    loaded4, read_put _ _ _, ?_, ?_, ?_, rfl⟩
  · simp (disch := decide) [jumpResult, writeRegister]
  · simpa (disch := decide) [q6, q5, q4, q3, q2, q1, jumpResult, writeRegister, writeMemory, patchRAM, advance] using input
  · simp (disch := decide) [jumpResult, writeRegister, writeMemory, patchRAM]

private theorem return_fetched {layout : Placement} {initial s : Machine} {base linkAddr : Address}
    {output : Region} (env : LinuxBoundary layout initial ⟨base, 24⟩ output)
    (stable : Kept initial s) (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 24 ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some (base + 4#64))
    (counter : s.regs.get? .x5 = some 0#64)
    (ret : s.regs.get? .x1 = some linkAddr)
    (linkAlign : Sail.BitVec.access linkAddr 0 = 0#1) :
    let (states, t) := returnPlan s base linkAddr
    StatePath base s (returnTrace base) states t ∧ Kept s t ∧ t.regs.get? .PC = some linkAddr ∧ t.mem = s.mem := by
  let middle := jumpResult s (base + 8#64) (base + 22#64)
  let final := jumpResult middle (base + 24#64) linkAddr
  have kept1 : Kept s middle := jump_keeps _ _ _
  have kept2 : Kept middle final := jump_keeps _ _ _
  have step1 : Retires base s [event base 0 1] middle := by
    apply stepFall env stable metadata loaded align fit 1 (base + 4#64) (base + 8#64) (base + 22#64)
      rfl pc (by rw [BitVec.add_assoc]; rfl) _ (read_put _ _ _) rfl kept1
    let prep := put s .nextPC (base + 8#64)
    have atPc : prep.regs.get? .PC = some (base + 4#64) := by simpa (disch := decide) [prep] using pc
    have count0 : prep.regs.get? .x5 = some 0#64 := by simpa (disch := decide) [prep] using counter
    have guard : Sail.BitVec.access (base + 4#64 + 18#64) 0 = 0#1 := by
      rw [BitVec.add_assoc]
      exact branch_aligned base align 22 (by decide)
    have h := run_branch prep _ 0#64 atPc count0 guard
      (env.profile prep (stable.trans (put_keeps s .nextPC _ rfl))).1
    simp only [BitVec.add_assoc] at h
    exact h
  have step2 : Retires base middle [event base 0 7] final := by
    apply stepFall env (stable.trans kept1) metadata loaded align fit 7 (base + 22#64) (base + 24#64) linkAddr
      rfl (read_put _ _ _) (by rw [BitVec.add_assoc]; rfl) _ (read_put _ _ _) rfl kept2
    let prep := put middle .nextPC (base + 24#64)
    have profile := env.profile prep (stable.trans (kept1.trans (put_keeps middle .nextPC _ rfl)))
    have atLink : prep.regs.get? .x1 = some linkAddr := by simpa (disch := decide) [prep, middle, jumpResult] using ret
    exact run_link_return prep linkAddr (base + 24#64) atLink (read_put _ _ _) linkAlign profile.1 profile.2
  exact ⟨.more step1 (.more step2 (.stop _)), kept1.trans kept2, read_put _ _ _, rfl⟩

private theorem outputMemory_eq_mem (layout : Placement) (a b : Machine) (p : Address)
    (bytes : List (BitVec 8)) (same : a.mem = b.mem) :
    (outputMemory layout a p bytes).mem = (outputMemory layout b p bytes).mem := by
  induction bytes generalizing a b p with
  | nil => exact same
  | cons byte rest ih =>
    apply ih
    simp [patchRAM, same]

private theorem loop_fetched {layout : Placement} {initial s : Machine} {base ptr value linkAddr : Address}
    {output : Region} (env : LinuxBoundary layout initial ⟨base, 24⟩ output)
    (stable : Kept initial s) (metadata : RAMFrame layout.ordinary initial s)
    (loaded : CodeLoaded layout base s)
    (align : base.toNat % 4 = 0) (fit : base.toNat + 24 ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some (base + 4#64))
    (atPtr : s.regs.get? .x10 = some ptr) (input : s.regs.get? .x11 = some value)
    (ret : s.regs.get? .x1 = some linkAddr) (linkAlign : Sail.BitVec.access linkAddr 0 = 0#1)
    (n : Nat) (bound : n ≤ 8) (counter : s.regs.get? .x5 = some (bitCount n))
    (granted : Span output ptr n) :
    let (states, t) := loopPlan layout base value linkAddr n s ptr
    StatePath base s (loopTrace base n ptr) states t ∧ Kept s t ∧ t.regs.get? .PC = some linkAddr ∧
      t.mem = (outputMemory layout s ptr (encode value n)).mem := by
  induction n generalizing s ptr with
  | zero => exact return_fetched env stable metadata loaded align fit pc counter ret linkAlign
  | succ n ih =>
    have owner : output.Contains ptr := by simpa using granted 0 (by omega)
    let middle := (iterationPlan layout s base ptr value n).2
    obtain ⟨first, kept, code, pc', ptr', input', counter', stored⟩ :=
      iteration_fetched env stable metadata loaded align fit pc atPtr input n (by omega) counter owner
    have ret' : middle.regs.get? .x1 = some linkAddr :=
      (kept.protectedRegisters .x1 rfl).trans ret
    have remaining : Span output (ptr + 1#64) n := by
      intro j valid
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact granted (1 + j) (by omega)
    have memoryFrame : RAMFrame layout.ordinary s middle :=
      (RAMFrame.insert (env.outputOrdinary ptr owner) (byteAt value n)).trans (RAMFrame.same stored)
    obtain ⟨rest, frame, returns, mem⟩ := ih (stable.trans kept) (metadata.trans memoryFrame) code pc' ptr' input' ret'
      (by omega) counter' remaining
    refine ⟨first.append rest, kept.trans frame, returns, mem.trans ?_⟩
    exact outputMemory_eq_mem layout middle (patchRAM s (layout.physical ptr) (byteAt value n))
      (ptr + 1#64) (encode value n) stored

/-- Fully fetched STORE BE execution on the pinned RV64 model under the
ordinary-RAM Linux mapping and user-mode CPU grants. -/
theorem fetchedCall_tagged {layout : Placement} {s : Machine} {base ptr value n linkAddr : Address}
    (env : LinuxBoundary layout s ⟨base, 24⟩ ⟨ptr, n.toNat⟩)
    (loaded : CodeLoaded layout base s) (align : base.toNat % 4 = 0)
    (fit : base.toNat + 24 ≤ 2 ^ 64) (outputFit : ptr.toNat + n.toNat ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some base) (atPtr : s.regs.get? .x10 = some ptr)
    (input : s.regs.get? .x11 = some value) (atN : s.regs.get? .x12 = some n)
    (ret : s.regs.get? .x1 = some linkAddr) (linkAlign : Sail.BitVec.access linkAddr 0 = 0#1)
    (bound : n.toNat ≤ 8) :
    let (states, t) := callPlan layout base ptr value linkAddr n.toNat s
    StatePath base s (publicTrace base ptr n.toNat) states t ∧ Kept s t ∧ t.regs.get? .PC = some linkAddr ∧
      t.mem = (outputMemory layout s ptr (encode value n.toNat)).mem := by
  let initialized := writeRegister s (base + 4#64) .x5 (bitCount n.toNat)
  have keep : Kept s initialized := register_keeps _ _ .x5 _ rfl
  have initial : Retires base s [event base 0 0] initialized := by
    apply stepFall env (Kept.refl _) (RAMFrame.refl _ _) loaded align fit 0 base (base + 4#64) (base + 4#64)
      (by simp [siteAt, sites]) pc rfl _ (by simp (disch := decide)) rfl keep
    apply run_initial
    simpa (disch := decide) using atN
  have grant : Span ⟨ptr, n.toNat⟩ ptr n.toNat := by
    intro i valid
    have fitValue : ptr.toNat + i < 2 ^ 64 := by omega
    have fitIndex : i < 2 ^ 64 := by omega
    unfold Region.Contains
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitIndex, Nat.mod_eq_of_lt fitValue]
    change ptr.toNat ≤ ptr.toNat + i ∧ ptr.toNat + i < ptr.toNat + n.toNat
    exact ⟨by omega, by omega⟩
  obtain ⟨rest, frame, returns, memory⟩ :=
    loop_fetched env keep (RAMFrame.same rfl) loaded align fit (read_put _ _ _)
      (by simpa (disch := decide) [initialized, writeRegister] using atPtr)
      (by simpa (disch := decide) [initialized, writeRegister] using input)
      (by simpa (disch := decide) [initialized, writeRegister] using ret) linkAlign n.toNat bound
      (by simp (disch := decide) [initialized, writeRegister]) grant
  exact ⟨.more initial rest, keep.trans frame, returns, memory.trans (outputMemory_eq_mem layout initialized s ptr _ rfl)⟩

theorem fetchedCall {layout : Placement} {s : Machine} {base ptr value n linkAddr : Address}
    (env : LinuxBoundary layout s ⟨base, 24⟩ ⟨ptr, n.toNat⟩)
    (loaded : CodeLoaded layout base s) (align : base.toNat % 4 = 0)
    (fit : base.toNat + 24 ≤ 2 ^ 64) (outputFit : ptr.toNat + n.toNat ≤ 2 ^ 64)
    (pc : s.regs.get? .PC = some base) (atPtr : s.regs.get? .x10 = some ptr)
    (input : s.regs.get? .x11 = some value) (atN : s.regs.get? .x12 = some n)
    (ret : s.regs.get? .x1 = some linkAddr) (linkAlign : Sail.BitVec.access linkAddr 0 = 0#1)
    (bound : n.toNat ≤ 8) :
    ∃ t, Retires base s (publicTrace base ptr n.toNat) t ∧ Kept s t ∧ t.regs.get? .PC = some linkAddr ∧
      t.mem = (outputMemory layout s ptr (encode value n.toNat)).mem := by
  obtain ⟨tagged, frame, returns, memory⟩ :=
    fetchedCall_tagged env loaded align fit outputFit pc atPtr input atN ret linkAlign bound
  exact ⟨_, tagged.forget, frame, returns, memory⟩

theorem publicTrace_length (base ptr : Address) (n : Nat) :
    (publicTrace base ptr n).length = 6 * n + 3 := by
  have each (p : Address) : (loopTrace base n p).length = 6 * n + 2 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      simp [loopTrace, iterationTrace, ih]
      omega
  simp [publicTrace, each]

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
    (base ptr value a : Address) (byte : BitVec 8) (i : Nat) (apart : a ≠ layout.physical ptr) :
    iterationPlan layout (patchRAM s a byte) base ptr value i =
      patchPlan (iterationPlan layout s base ptr value i) a byte := by
  simp only [iterationPlan, patchPlan, advance_patch, reg_patch, jump_patch, write_patch _ _ _ _ _ _ apart,
    List.map_cons, List.map_nil]

private theorem return_plan_patch (s : Machine) (base linkAddr a : Address) (b : BitVec 8) :
    returnPlan (patchRAM s a b) base linkAddr = patchPlan (returnPlan s base linkAddr) a b := by
  simp only [returnPlan, patchPlan, jump_patch, List.map_cons, List.map_nil]

private theorem loop_plan_patch (layout : Placement) (base value linkAddr ptr a : Address)
    (n : Nat) (s : Machine) (b : BitVec 8)
    (apart : ∀ i, i < n → a ≠ layout.physical (ptr + BitVec.ofNat 64 i)) :
    loopPlan layout base value linkAddr n (patchRAM s a b) ptr =
      patchPlan (loopPlan layout base value linkAddr n s ptr) a b := by
  induction n generalizing s ptr with
  | zero => exact return_plan_patch s base linkAddr a b
  | succ n ih =>
    have head : a ≠ layout.physical ptr := by simpa using apart 0 (by omega)
    have tail (i : Nat) (h : i < n) : a ≠ layout.physical (ptr + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact apart (1 + i) (by omega)
    simp only [loopPlan, iteration_plan_patch _ _ _ _ _ _ _ _ head, patchPlan, ih _ _ tail,
      List.map_append]

theorem call_plan_patch (layout : Placement) (base ptr value linkAddr a : Address)
    (n : Nat) (s : Machine) (b : BitVec 8)
    (apart : ∀ i, i < n → a ≠ layout.physical (ptr + BitVec.ofNat 64 i)) :
    callPlan layout base ptr value linkAddr n (patchRAM s a b) =
      patchPlan (callPlan layout base ptr value linkAddr n s) a b := by
  simp only [callPlan, reg_patch, loop_plan_patch _ _ _ _ _ _ _ _ _ apart, patchPlan, List.map_cons]

end Discv5.StoreBE.RISCV64
