import ImportedProofs.Discv5PacketDecode.ARM64.CopyEntry
import Proofs.Discv5LoadBEARM64

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.LoadBE.ARM64 (Access ObservedStep Retires Granted)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem load_word_offsets : ∀ i : Fin 8,
    (Discv5.LoadBE.ARM64.program 0).readWordOff (4 * i.val) = some Discv5.LoadBE.ARM64.words[i.val]! := by
  decide +kernel

private theorem load_fetch (base : Addr) (i : Fin 8) :
    (Discv5.LoadBE.ARM64.program base).fetch (base + BitVec.ofNat 64 (4 * i.val)) =
      decode Discv5.LoadBE.ARM64.words[i.val]! := by
  have fit : 4 * i.val < 2^64 := by have := i.isLt; omega
  have delta : ((base + BitVec.ofNat 64 (4 * i.val)) - (Discv5.LoadBE.ARM64.program base).base).toNat =
      4 * i.val := by
    change ((base + BitVec.ofNat 64 (4 * i.val)) - base).toNat = _
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have plain : (Discv5.LoadBE.ARM64.program base).externAt? (base + BitVec.ofNat 64 (4 * i.val)) = none := by
    simp [Discv5.LoadBE.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  simp only [Program.fetch, plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, delta]
  change ((Discv5.LoadBE.ARM64.program 0).readWordOff (4 * i.val)).bind decode = _
  rw [load_word_offsets]
  rfl

theorem loadBE_image {base : Addr} {mem : Memory}
    (loaded : (Discv5.LoadBE.ARM64.program base).CodeLoaded mem) :
    Discv5.LoadBE.ARM64.ImageLoaded base mem := by
  intro i
  let pc := base + BitVec.ofNat 64 (4 * i.val)
  change pc.toNat % 4 = 0 ∧ mem.canExec pc 4 = true ∧ mem.read32 pc = Discv5.LoadBE.ARM64.words[i.val]!
  have static : ∀ j : Fin 8, (decode Discv5.LoadBE.ARM64.words[j.val]!).isSome = true := by decide +kernel
  obtain ⟨op, h⟩ := Option.isSome_iff_exists.mp (static i)
  have fetched := actual_fetch loaded ((load_fetch base i).trans h)
  have raw : (Discv5.LoadBE.ARM64.program base).readWordOff (4 * i.val) =
      some Discv5.LoadBE.ARM64.words[i.val]! := load_word_offsets i
  exact ⟨fetched.1, fetched.2, loaded_readWord (prog := Discv5.LoadBE.ARM64.program base) (off := 4 * i.val) loaded raw⟩

private theorem load_idx {base p : Addr} (h : (⟨base, 32⟩ : Region).Contains p)
    (baseAlign : base.toNat % 4 = 0) (pAlign : p.toNat % 4 = 0) :
    ∃ i : Fin 8, p = base + BitVec.ofNat 64 (4 * i.val) := by
  have below : p.toNat - base.toNat < 32 := by
    have lo : base.toNat ≤ p.toNat := h.1
    have hi : p.toNat < base.toNat + 32 := h.2
    omega
  let i : Fin 8 := ⟨(p.toNat - base.toNat) / 4, by omega⟩
  refine ⟨i, ?_⟩
  conv => lhs; rw [← address_reconstruct base p]
  rw [BitVec.toNat_sub_of_le h.1]
  congr 2
  change p.toNat - base.toNat = 4 * ((p.toNat - base.toNat) / 4)
  have := h.1
  omega

private def beAccess (event : Access) : Crypto.Baseline.AccessEvent where
  reads p := (∃ i < 4, p = event.1 + BitVec.ofNat 64 i) ∨ event.2 = some p
  writes _ := False
  releases _ := False
  changesProtection _ := False

private theorem load_access (s : State) (op : Instr) (allowed : op ∈ Discv5.LoadBE.ARM64.instructions) :
    observedAccessEvent (instructionObservation op s) = beAccess (Discv5.LoadBE.ARM64.observe s op) := by
  simp only [Discv5.LoadBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold observedAccessEvent beAccess
    congr 1
  all_goals funext p
  all_goals
    simp [instructionObservation, Discv5.LoadBE.ARM64.observe, dataAccesses, MemWidth.bytes, evalAddrMode]
  · simp [eq_comm]

def loadBEObservations (sp lr : Addr) : List Access → List InstructionObservation
  | [] => []
  | e :: rest =>
    let accesses := e.2.toList.map (fun a => (⟨false, a, 1⟩ : DataAccess))
    ⟨e.1, (rest.head?.map Prod.fst).getD lr, sp, sp, accesses⟩ :: loadBEObservations sp lr rest

private theorem load_step_data (s : State) (op : Instr) (allowed : op ∈ Discv5.LoadBE.ARM64.instructions) :
    dataAccesses op s = (Discv5.LoadBE.ARM64.observe s op).2.toList.map
      (fun a => (⟨false, a, 1⟩ : DataAccess)) := by
  simp only [Discv5.LoadBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem load_replay_head {base : Addr} {s t : State} {events : List Access}
    (run : Retires (Discv5.LoadBE.ARM64.program base) events s t) :
    (events.head?.map Prod.fst).getD t.pc = s.pc := by
  cases run with
  | done => rfl
  | next head _ => cases head; rfl

private theorem replay_be {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State} {trace : List Access}
    (ran : Retires (Discv5.LoadBE.ARM64.program loadBE) trace s t)
    (loaded : (Discv5.LoadBE.ARM64.program loadBE).CodeLoaded s.mem)
    (sites : ∀ e ∈ trace, (⟨loadBE, 32⟩ : Region).Contains e.1) (live : t.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length = trace.length ∧ events.map observedAccessEvent = trace.map beAccess ∧
      events = loadBEObservations s.sp t.pc trace := by
  induction ran with
  | done s => exact ⟨[], .nil _ live, rfl, rfl, rfl⟩
  | @next event trace s midway t head tail ih =>
    cases head with
    | @exec op running fetched member frame =>
      have align : s.pc.toNat % 4 = 0 := by
        unfold Program.fetchMem at fetched
        split at fetched
        · contradiction
        split at fetched
        · contradiction
        · simpa using ‹¬ s.pc.toNat % 4 ≠ 0›
      have wherePC := sites _ List.mem_cons_self
      change (⟨loadBE, 32⟩ : Region).Contains s.pc at wherePC
      obtain ⟨i, atIndex⟩ := load_idx wherePC (codeLoaded_iff.mp loaded).1 align
      have fetch : (Discv5.LoadBE.ARM64.program loadBE).fetch s.pc = some op := by
        have liveWord := (loadBE_image loaded i).2.2
        rw [← atIndex] at liveWord
        have instr : decode Discv5.LoadBE.ARM64.words[i.val]! = some op := by
          unfold Program.fetchMem at fetched
          split at fetched
          · contradiction
          split at fetched
          · contradiction
          split at fetched
          · contradiction
          rwa [liveWord] at fetched
        rw [atIndex, load_fetch, instr]
      have effect : (Discv5.LoadBE.ARM64.program loadBE).evalInst op s = execute op s := by
        simp only [Discv5.LoadBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have form : Operation op := by
        apply Operation.localStep
        simp only [Discv5.LoadBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      obtain ⟨events, rest, len, grants, exactTrace⟩ := ih (frame.1 ▸ loaded)
        (fun e h => sites _ (List.mem_cons_of_mem _ h)) live
      refine ⟨_, @LinkedExecution.step Routine (imageAt base copy ctr loadBE calls) s t op .loadBE events
        form running fetch fetched (effect ▸ rest), congrArg Nat.succ len,
        by rw [List.map_cons, List.map_cons, load_access s _ member, grants], ?_⟩
      have flow := load_replay_head tail
      have stack := frame.2
      rw [effect] at flow stack exactTrace
      rw [exactTrace, stack]
      simp only [loadBEObservations, flow]
      unfold instructionObservation
      change InstructionObservation.mk s.pc (execute op s).pc s.sp (execute op s).sp (dataAccesses op s) :: _ = _
      rw [stack, load_step_data s op member]
      rfl

theorem loadBE_call {base copy ctr : Addr} {calls : CallWords} {s : State} {n : Nat}
    (entry : Discv5.LoadBE.ARM64.Entry s n) (code : (Discv5.LoadBE.ARM64.program s.pc).CodeLoaded s.mem)
    {permission : BorrowScope}
    (fetch : ∀ p, (⟨s.pc, 32⟩ : Region).Contains p → permission.protected p)
    (read : ∀ p, (⟨s.readReg64 .x0, n⟩ : Region).Contains p → permission.protected p) :
    ∃ t events, LinkedExecution (imageAt base copy ctr s.pc calls) s events t ∧
      t.pc = s.readReg64 .lr ∧ t.status = .Running ∧
      events.length ≤ 44 ∧ t.mem = s.mem ∧ Discv5.LoadBE.ARM64.Preserves s t ∧
      (t.readReg64 .x0).toNat = Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.payload s n) ∧
      (∀ e ∈ events, CallAccess permission (observedAccessEvent e)) ∧
      events = loadBEObservations s.sp (s.readReg64 .lr)
        (Discv5.LoadBE.ARM64.callTrace s.pc (s.readReg64 .x0) n) := by
  let equal := _root_.ARM64.discv5_load_be.equal
  obtain ⟨t, trace, complete, count, bound, _, _⟩ := equal.termination s n entry
  have ⟨ret, _, live, abi⟩ := equal.abi s n t trace entry complete
  have ⟨access, memory⟩ := equal.memorySafety s n t trace entry complete
  have value := (equal.reference s n t trace entry complete).1
  have sites (e : Access) (seen : e ∈ trace) : (⟨s.pc, 32⟩ : Region).Contains e.1 := by
    have inCode := (access e seen).1 0 (by decide)
    simpa using inCode
  obtain ⟨events, ran, len, observed, exactTrace⟩ := replay_be (base := base) (copy := copy) (ctr := ctr) (calls := calls)
    complete.1 code sites live
  obtain ⟨_, canonical, _⟩ := Discv5.LoadBE.ARM64.callable s n entry.toCallEntry
  have matching := (Discv5.LoadBE.ARM64.replay_deterministic s.pc complete.1 canonical
    (count.trans (Discv5.LoadBE.ARM64.callTrace_length _ _ _).symm)).2
  refine ⟨t, events, ran, ret, live, len ▸ bound, memory, abi, value, ?_, by rw [exactTrace, matching, ret]; rfl⟩
  intro e seen
  have image := List.mem_map_of_mem (f := observedAccessEvent) seen
  rw [observed] at image
  obtain ⟨item, belongs, eq⟩ := List.mem_map.mp image
  rw [← eq]
  let yes := access item belongs
  refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  intro p h
  rcases h with ⟨i, hi, rfl⟩ | r
  · exact fetch _ (yes.1 i hi)
  · exact read _ (yes.2.2 p r).1

end Discv5.PacketDecode.ARM64
