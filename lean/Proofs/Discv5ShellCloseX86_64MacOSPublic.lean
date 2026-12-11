import Proofs.Discv5ShellCloseX86_64MacOSExecution

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def stackAt (sp : Val) (n : Nat) : Val := sp - BitVec.ofNat 64 (8*n)

def eventAt (base : Val) (i : Site) (reads writes : List (Val × Nat) := []) : Observation :=
  ⟨i.address base, i.width, reads, writes, none⟩

def publicHead (base sp ctx : Val) : List Observation :=
  (List.range 6).map (fun i => ⟨base + BitVec.ofNat 64 mainOffsets[i]!, if i < 2 then 1 else 2,
      [], [(stackAt sp (i+1),8)], none⟩) ++
  [eventAt base (wrap 6), eventAt base (wrap 7), eventAt base (wrap 8) [(ctx,8)],
   eventAt base (wrap 9), eventAt base (wrap 10)]

def publicPath (loader : Loader) (base sp ctx descriptor : Val) : List Observation :=
  if descriptor = closed then [] else
  [eventAt base (wrap 11) [] [(ctx,8)], eventAt base (wrap 12),
   eventAt base (wrap 13) [] [(stackAt sp 8,8)], eventAt base .stub [(lazySlot base,8)]] ++
  (match loader.binding with
   | .resolved => []
   | .unresolved =>
     [eventAt base (.helper 0) [] [(stackAt sp 9,8)], eventAt base (.helper 1),
      eventAt base (.common 0), eventAt base (.common 1) [] [(stackAt sp 10,8)],
      eventAt base (.common 2) [(binderSlot base,8)],
      ⟨loader.binderAPI, 0, [(stackAt sp 10,16)], [(lazySlot base,8)],
        some (.resolve bindIndex (loaderCookie base) (lazySlot base))⟩]) ++
  [⟨loader.closeAPI, 0, [(stackAt sp 8,8)], [], some (.close (Value.trunc .d descriptor))⟩]

def publicTail (base sp : Val) : List Observation :=
  [eventAt base (wrap 14), eventAt base (wrap 15),
   eventAt base (wrap 16) [(stackAt sp 6,8)], eventAt base (wrap 17) [(stackAt sp 5,8)],
   eventAt base (wrap 18) [(stackAt sp 4,8)], eventAt base (wrap 19) [(stackAt sp 3,8)],
   eventAt base (wrap 20) [(stackAt sp 2,8)], eventAt base (wrap 21) [(stackAt sp 1,8)],
   eventAt base (wrap 22) [(sp,8)]]

def publicTrace (loader : Loader) (base sp ctx descriptor : Val) : List Observation :=
  publicHead base sp ctx ++ publicPath loader base sp ctx descriptor ++ publicTail base sp

private theorem prologue_public (s : Cpu) (n : Nat) :
    prologueTrace s n = (List.range n).map (fun i =>
      ⟨s.rip + BitVec.ofNat 64 mainOffsets[i]!, if i < 2 then 1 else 2, [],
        [(stackAt s.regs.rsp (i+1),8)], none⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prologueTrace, ih, List.range_succ, List.map_append]; rfl

theorem head_public (s : Cpu) :
    headTrace s = publicHead s.rip s.regs.rsp s.regs.rdi := by
  unfold headTrace publicHead
  rw [prologue_public, List.append_assoc]
  congr 1
  change [Observation.mk (s.rip + 10) 4 [] [] none,
    Observation.mk (s.rip + 14) 3 [] [] none,
    Observation.mk (s.rip + 14 + 3) 3 [(s.regs.rdi + 0#64 + 0#64,8)] [] none,
    Observation.mk (s.rip + 14 + 3 + 3) 4 [] [] none,
    Observation.mk (s.rip + 14 + 3 + 3 + 4) 2 [] [] none] =
    [Observation.mk (s.rip + 10) 4 [] [] none,
     Observation.mk (s.rip + 14) 3 [] [] none,
     Observation.mk (s.rip + 17) 3 [(s.regs.rdi,8)] [] none,
     Observation.mk (s.rip + 20) 4 [] [] none,
     Observation.mk (s.rip + 24) 2 [] [] none]
  simp only [BitVec.add_zero, BitVec.add_assoc]
  rfl

private theorem call_public (base sp ctx : Val) (u : Cpu)
    (pc : u.rip = base + 26) (arg : u.regs.rbx = ctx) (stk : u.regs.rsp = stackAt sp 7) :
    callTrace u =
      [eventAt base (wrap 11) [] [(ctx,8)], eventAt base (wrap 12),
       eventAt base (wrap 13) [] [(stackAt sp 8,8)]] := by
  change
    [(⟨u.rip,7,[],[(u.regs.rbx + 0#64 + 0#64,8)],none⟩ : Observation), (⟨u.rip + 7,2,[],[],none⟩ : Observation),
     (⟨u.rip + 7 + 2,5,[],[(u.regs.rsp - 8#64,8)],none⟩ : Observation)] =
      [(⟨base + 26,7,[],[(ctx,8)],none⟩ : Observation), (⟨base + 33,2,[],[],none⟩ : Observation),
       (⟨base + 35,5,[],[(stackAt sp 8,8)],none⟩ : Observation)]
  rw [pc, arg, stk]
  simp only [stackAt, BitVec.add_zero, BitVec.add_assoc, BitVec.sub_sub]
  rfl

private theorem stub_public (base : Val) (u : Cpu) (pc : u.rip = stubPC base) :
    observe u Site.stub.opcode = eventAt base .stub [(lazySlot base,8)] := by
  change (⟨u.rip,6,[(u.rip + 6 + 0x4014,8)],[],none⟩ : Observation) =
    (⟨stubPC base + 0#64,6,[(lazySlot base,8)],[],none⟩ : Observation)
  rw [pc, BitVec.add_zero]
  rfl

private theorem lazy_public (base sp : Val) (loader : Loader) (u : Cpu)
    (pc : u.rip = helperPC base) (stk : u.regs.rsp = stackAt sp 8) :
    helperTrace base u ++ [bindEvent base (atBinder base loader u)] =
    [eventAt base (.helper 0) [] [(stackAt sp 9,8)], eventAt base (.helper 1),
     eventAt base (.common 0), eventAt base (.common 1) [] [(stackAt sp 10,8)],
     eventAt base (.common 2) [(binderSlot base,8)],
     ⟨loader.binderAPI, 0, [(stackAt sp 10,16)], [(lazySlot base,8)],
      some (.resolve bindIndex (loaderCookie base) (lazySlot base))⟩] := by
  change
    [(⟨u.rip,5,[],[(u.regs.rsp - 8#64,8)],none⟩ : Observation), (⟨u.rip + 5,5,[],[],none⟩ : Observation),
     (⟨commonPC base,7,[],[],none⟩ : Observation), (⟨commonPC base + 7,2,[],[(u.regs.rsp - 8#64 - 8#64,8)],none⟩ : Observation),
     (⟨commonPC base + 7 + 2,6,[(commonPC base + 7 + 2 + 6 + 0x2f67,8)],[],none⟩ : Observation),
     ⟨loader.binderAPI,0,[(u.regs.rsp - 8#64 - 8#64,16)],[(lazySlot base,8)],
       some (.resolve bindIndex (loaderCookie base) (lazySlot base))⟩] = _
  change _ = [Observation.mk (helperPC base + 0#64) 5 [] [(stackAt sp 9,8)] none,
    Observation.mk (helperPC base + 5) 5 [] [] none,
    Observation.mk (commonPC base + 0#64) 7 [] [] none,
    Observation.mk (commonPC base + 7) 2 [] [(stackAt sp 10,8)] none,
    Observation.mk (commonPC base + 9) 6 [(commonPC base + 15 + 0x2f67,8)] [] none,
    Observation.mk loader.binderAPI 0 [(stackAt sp 10,16)] [(lazySlot base,8)]
      (some (.resolve bindIndex (loaderCookie base) (lazySlot base)))]
  rw [pc, stk]
  simp only [stackAt, BitVec.add_zero, BitVec.add_assoc, BitVec.sub_sub]
  rfl

theorem path_public {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) :
    pathTrace loader regs s = publicPath loader s.rip s.regs.rsp s.regs.rdi (found s) := by
  by_cases h : found s = closed
  · simp only [pathTrace, publicPath, if_pos h]
  · have facts := afterBranchFacts entry
    have liveFd : (slot owned == closed) = false := by
      rw [← entry.descriptor]
      exact Bool.eq_false_iff.mpr (fun eq => h (beq_iff_eq.mp eq))
    have pc := facts.2.2.2.2.2.trans (if_neg (by rw [liveFd]; decide))
    have call := call_public s.rip s.regs.rsp s.regs.rdi (afterBranch s) pc facts.2.2.2.1 facts.2.2.1
    have stub := stub_public s.rip (ownedCall s) (ownedCallFacts entry).2.2.2.2
    have api := closeFacts entry regs
    have endEvent : closeEvent (atClose loader regs s) =
        ⟨loader.closeAPI,0,[(stackAt s.regs.rsp 8,8)],[],some (.close (Value.trunc .d (found s)))⟩ := by
      unfold closeEvent
      rw [api.2.2.2.2, api.2.2.1, api.2.2.2.1, found, entry.descriptor]
      rfl
    cases mode : loader.binding with
    | resolved =>
      simp only [pathTrace, publicPath, if_neg h, importTrace, mode, List.append_nil,
        call, stub, endEvent, List.append_assoc]
      rfl
    | unresolved =>
      have helperPCExact : (importEntry loader s).rip = helperPC s.rip := by
        change importTarget loader s.rip = helperPC s.rip
        simp [importTarget, mode, Binding.address]
      have helper := lazy_public s.rip s.regs.rsp loader (importEntry loader s)
        helperPCExact (ownedCallFacts entry).2.2.1
      simp only [pathTrace, publicPath, if_neg h, importTrace, mode, call, stub, endEvent, helper, List.append_assoc]
      rfl

private def publicPop (s : Cpu) (n : Nat) : Observation :=
  ⟨s.rip + BitVec.ofNat 64 mainOffsets[16+n]!, popLength n, [(stackAt s.regs.rsp (6-n),8)], [], none⟩

private theorem pops_public (s u : Cpu)
    (pc : u.rip = (wrap 16).address s.rip) (sp : u.regs.rsp = spillAddress s 6)
    (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    popTrace u n = (List.range n).map (publicPop s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := pop_properties s u pc sp live n (by omega)
    rw [popTrace, ih (by omega), List.range_succ, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, publicPop, old.2.2.1, old.2.2.2]
    rfl

theorem tail_public {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    tailTrace (ready loader regs c s) = publicTail s.rip s.regs.rsp := by
  let u := ready loader regs c s
  let z := Discv5.ShellClose.X86_64.Linux.zeroStatus u
  let v := undoAlign z
  have facts := readyFacts entry regs c
  have zf := zeroFacts u
  have pc : z.rip = s.rip + 42 := by
    rw [zf.2.2.2.1, facts.2.2.1]
    change s.rip + 40 + 2 = _
    rw [BitVec.add_assoc]
    rfl
  have vpc : v.rip = (wrap 16).address s.rip := by
    change z.rip + 4 = s.rip + 46
    rw [pc, BitVec.add_assoc]
    rfl
  have sp : v.regs.rsp = spillAddress s 6 := by
    change z.regs.rsp + 8#64 = _
    rw [zf.2.2.1, facts.2.2.2, ← show spillAddress s 6 - 8#64 = spillAddress s 7 from spill_one_less _ _,
      BitVec.sub_add_cancel]
  have live := zf.1.trans facts.1
  have pops := pops_public s v vpc sp live 6 (by decide)
  have state := pop_properties s v vpc sp live 6 (by decide)
  have last : observe (popState v 6) (wrap 22).opcode = eventAt s.rip (wrap 22) [(s.regs.rsp,8)] := by
    change (⟨(popState v 6).rip,1,[((popState v 6).regs.rsp,8)],[],none⟩ : Observation) = _
    rw [state.2.2.1, state.2.2.2]
    change (⟨_,1,[(s.regs.rsp - 0#64,8)],[],none⟩ : Observation) = _
    rw [BitVec.sub_zero]
    rfl
  have zObs : observe z (wrap 15).opcode = eventAt s.rip (wrap 15) := by
    change (⟨z.rip,4,[],[],none⟩ : Observation) = _
    rw [pc]
    rfl
  have uObs : observe u (wrap 14).opcode = eventAt s.rip (wrap 14) := by
    change (⟨u.rip,2,[],[],none⟩ : Observation) = _
    rw [facts.2.2.1]
    rfl
  change [observe u (wrap 14).opcode, observe z (wrap 15).opcode] ++ popTrace v 6 ++
    [observe (popState v 6) (wrap 22).opcode] = _
  rw [pops, uObs, zObs, last]
  rfl

theorem trace_public {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    trace loader regs c s = publicTrace loader s.rip s.regs.rsp s.regs.rdi (found s) := by
  rw [trace, head_public, path_public entry, tail_public entry]
  rfl

end Discv5.ShellClose.X86_64.MacOS
