import ImportedProofs.Discv5PacketDecode.ARM64.Native

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (AccessEvent BorrowScope CallAccess)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.Copy.ARM64 (Observation Replay AtSite)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem copy_fetch (base : Addr) (i : Fin 12) :
    (Discv5.Copy.ARM64.program base).fetch (base + BitVec.ofNat 64 (4 * i.val)) =
      some Discv5.Copy.ARM64.instructions[i.val]! := by
  have inside : 4 * i.val < 2^64 := by have := i.isLt; omega
  have decoded : ∀ j : Fin 12,
      ((Discv5.Copy.ARM64.program 0).readWordOff (4 * j.val)).bind decode =
        some Discv5.Copy.ARM64.instructions[j.val]! := by decide +kernel
  have offset : ((base + BitVec.ofNat 64 (4 * i.val)) -
      (Discv5.Copy.ARM64.program base).base).toNat = 4 * i.val := by
    change ((base + BitVec.ofNat 64 (4 * i.val)) - base).toNat = _
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inside]
  have own : (Discv5.Copy.ARM64.program base).externAt? (base + BitVec.ofNat 64 (4 * i.val)) = none := by
    simp [Discv5.Copy.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
  simp only [Program.fetch, own, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, offset]
  exact decoded i

private def copyAccess (event : Observation) : AccessEvent where
  reads p := (∃ i, i < 4 ∧ p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a width, event.read = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  writes p := ∃ a width, event.write = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  releases _ := False
  changesProtection _ := False

private theorem observed_access (s : State) (op : Instr) (allowed : op ∈ Discv5.Copy.ARM64.instructions) :
    observedAccessEvent (instructionObservation op s) = copyAccess (Discv5.Copy.ARM64.observe s op) := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold observedAccessEvent copyAccess
    congr 1
  all_goals funext p
  all_goals
    simp [instructionObservation, Discv5.Copy.ARM64.observe, dataAccesses, evalAddrMode,
      Discv5.Copy.ARM64.compare, Discv5.Copy.ARM64.branchToBytes, Discv5.Copy.ARM64.loadWord,
      Discv5.Copy.ARM64.storeWord, Discv5.Copy.ARM64.subEight, Discv5.Copy.ARM64.wordBack,
      Discv5.Copy.ARM64.branchToRet, Discv5.Copy.ARM64.loadByte, Discv5.Copy.ARM64.storeByte,
      Discv5.Copy.ARM64.subOne, Discv5.Copy.ARM64.byteBack, Discv5.Copy.ARM64.ret, MemWidth.bytes]

private theorem copyOp_read (s : State) (op : Instr) (allowed : op ∈ Discv5.Copy.ARM64.instructions)
    (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) : (execute op s).mem.canRead p n = true := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact read
  · change (if ConditionHolds .CC s.pstate then s.setPC _ else s.advancePC).mem.canRead p n = true
    split <;> exact read
  · change (if !s.mem.canRead (s.readReg64 .x1) 8 then _ else _ : State).mem.canRead p n = true
    split <;> exact read
  · change (if !s.mem.canWrite (s.readReg64 .x0) 8 then _ else _ : State).mem.canRead p n = true
    split
    · exact read
    · exact canRead_write64 _ _ _ _ _ read
  · exact read
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.wordBack s).mem.canRead p n = true
    rw [Discv5.Copy.ARM64.wordBack_effect]
    exact read
  · change (if (s.readReg64 .x2 == 0#64) then s.setPC _ else s.advancePC).mem.canRead p n = true
    split <;> exact read
  · change (if !s.mem.canRead (s.readReg64 .x1) 1 then _ else _ : State).mem.canRead p n = true
    split <;> exact read
  · change (if !s.mem.canWrite (s.readReg64 .x0) 1 then _ else _ : State).mem.canRead p n = true
    split
    · exact read
    · exact canRead_write8 _ _ _ _ _ read
  · exact read
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.byteBack s).mem.canRead p n = true
    rw [Discv5.Copy.ARM64.byteBack_effect]
    exact read
  · exact read

def copyObservations (sp lr : Addr) : List Observation → List InstructionObservation
  | [] => []
  | e :: rest =>
    let accesses := e.read.toList.map (fun (a, n) => (⟨false, a, n⟩ : DataAccess)) ++
      e.write.toList.map (fun (a, n) => (⟨true, a, n⟩ : DataAccess))
    ⟨e.pc, (rest.head?.map (·.pc)).getD lr, sp, sp, accesses⟩ :: copyObservations sp lr rest

private theorem copy_step_stack (s : State) (op : Instr) (allowed : op ∈ Discv5.Copy.ARM64.instructions) :
    (execute op s).sp = s.sp := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · change (if ConditionHolds .CC s.pstate then s.setPC _ else s.advancePC).sp = s.sp
    split <;> rfl
  · change (if !s.mem.canRead (s.readReg64 .x1) 8 then _ else _ : State).sp = s.sp
    split <;> rfl
  · change (if !s.mem.canWrite (s.readReg64 .x0) 8 then _ else _ : State).sp = s.sp
    split <;> rfl
  · rfl
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.wordBack s).sp = _
    rw [wordBack_effect]
    rfl
  · change (if (s.readReg64 .x2 == 0#64) then s.setPC _ else s.advancePC).sp = s.sp
    split <;> rfl
  · change (if !s.mem.canRead (s.readReg64 .x1) 1 then _ else _ : State).sp = s.sp
    split <;> rfl
  · change (if !s.mem.canWrite (s.readReg64 .x0) 1 then _ else _ : State).sp = s.sp
    split <;> rfl
  · rfl
  · change ((Discv5.Copy.ARM64.program 0).evalInst Discv5.Copy.ARM64.byteBack s).sp = _
    rw [byteBack_effect]
    rfl
  · rfl

private theorem copy_step_data (s : State) (op : Instr) (allowed : op ∈ Discv5.Copy.ARM64.instructions) :
    dataAccesses op s =
      (Discv5.Copy.ARM64.observe s op).read.toList.map (fun (a, n) => (⟨false, a, n⟩ : DataAccess)) ++
      (Discv5.Copy.ARM64.observe s op).write.toList.map (fun (a, n) => (⟨true, a, n⟩ : DataAccess)) := by
  open Discv5.Copy.ARM64 in
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private theorem copy_replay_head {copy ret : Addr} {s t : State} {events : List Observation}
    (run : Replay copy ret s events t) : (events.head?.map (·.pc)).getD t.pc = s.pc := by
  cases run with
  | done => rfl
  | next _ _ _ _ =>
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    unfold Discv5.Copy.ARM64.observe
    split <;> rfl

private theorem replay_copy {base copy ctr loadBE returnPC : Addr} {calls : CallWords} {s t : State}
    {events : List Observation} (run : Replay copy returnPC s events t)
    (sites : ∀ e ∈ events, AtSite copy e) (live : t.status = .Running) :
    ∃ native, LinkedExecution (imageAt base copy ctr loadBE calls) s native t ∧
      native.length = events.length ∧ native.map observedAccessEvent = events.map copyAccess ∧
      (∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) ∧
      native = copyObservations s.sp t.pc events := by
  induction run with
  | done s => exact ⟨[], .nil s live, rfl, rfl, fun _ _ h => h, rfl⟩
  | @next s t op events running _ fetched tail ih =>
    have atSite := sites _ List.mem_cons_self
    have instr : (Discv5.Copy.ARM64.observe s op).instruction = op := by
      unfold Discv5.Copy.ARM64.observe
      split <;> rfl
    have origin : (Discv5.Copy.ARM64.observe s op).pc = s.pc := by
      unfold Discv5.Copy.ARM64.observe
      split <;> rfl
    have member := atSite.instruction_mem
    rw [instr] at member
    have allowed : Operation op := by
      apply Operation.localStep
      open Discv5.Copy.ARM64 in
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨index, loc, decoded⟩ := atSite
    rw [origin] at loc
    rw [instr] at decoded
    have static : (imageAt base copy ctr loadBE calls .copy).fetch s.pc = some op := by
      rw [loc, decoded]
      exact copy_fetch copy index
    obtain ⟨native, ran, len, access, read, low⟩ := ih (fun e h => sites e (List.mem_cons_of_mem _ h)) live
    have next : (Discv5.Copy.ARM64.program copy).evalInst op s = execute op s := by
      have same : evalSvc noSyscalls = noSyscalls := by
        funext state
        simp [evalSvc, noSyscalls, State.setStatus]
      change execInstWithSvc (evalSvc noSyscalls) op s = execute op s
      rw [same]
      rfl
    refine ⟨_, .step allowed running static fetched (next ▸ ran), congrArg Nat.succ len, ?_, ?_, ?_⟩
    · simp only [List.map_cons, observed_access _ _ member, access]
    · intro p n h
      apply read p n
      rw [next]
      exact copyOp_read s op member p n h
    · have sp := copy_step_stack s op member
      have flow := copy_replay_head tail
      rw [next] at low flow
      rw [low, sp]
      simp only [copyObservations, flow]
      congr 1
      change InstructionObservation.mk s.pc (execute op s).pc s.sp (execute op s).sp
        (dataAccesses op s) = _
      rw [sp, copy_step_data s op member, origin]

theorem copy_call {base ctr loadBE : Addr} {calls : CallWords} {s : State}
    (entry : Discv5.Copy.ARM64.Entry s) {permission : BorrowScope}
    (fetch : ∀ p, Discv5.Copy.ARM64.Within s.pc 48 p → permission.protected p)
    (read : ∀ p, Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s) p →
      permission.protected p)
    (write : ∀ p, Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) p →
      permission.exclusive p) :
    ∃ out events native, Discv5.Copy.ARM64.Completed s out events ∧
      LinkedExecution (imageAt base s.pc ctr loadBE calls) s native out ∧
      native.length ≤ 5 * Discv5.Copy.ARM64.size s + 4 ∧
      Discv5.Copy.ARM64.kept out = Discv5.Copy.ARM64.kept s ∧
      Discv5.Copy.ARM64.destination out = Discv5.Copy.ARM64.destination s + BitVec.ofNat 64 (Discv5.Copy.ARM64.size s) ∧
      Discv5.Copy.ARM64.readBytes out.mem (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) =
        Discv5.Copy.reference (Discv5.Copy.ARM64.readBytes s.mem
          (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s)) ∧
      (∀ e ∈ native, CallAccess permission (observedAccessEvent e)) ∧
      (∀ p, ¬Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.destination s) (Discv5.Copy.ARM64.size s) p →
        out.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      native = copyObservations s.sp (s.readReg64 .lr)
        (Discv5.Copy.ARM64.callTrace s.pc (Discv5.Copy.ARM64.destination s)
          (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s)) := by
  let equal := _root_.ARM64.discv5_copy.equal
  obtain ⟨out, events, done, _, _, bound, unique, _⟩ := equal.termination s entry
  obtain ⟨canonical, replay, ret, kept, _, _⟩ := Discv5.Copy.ARM64.wholeCall entry.cursor rfl
  have complete : Discv5.Copy.ARM64.Completed s canonical _ :=
    ⟨replay, ret, (Discv5.Copy.ARM64.kept_status kept).trans entry.cursor.live.running⟩
  obtain ⟨rfl, rfl⟩ := unique _ _ complete
  have sites (e : Observation)
      (present : e ∈ Discv5.Copy.ARM64.callTrace s.pc (s.readReg64 .x0)
        (s.readReg64 .x1) (Discv5.Copy.ARM64.size s)) : AtSite s.pc e :=
    (Discv5.Copy.ARM64.callFacts present).1
  obtain ⟨native, ran, length, access, readable, low⟩ := replay_copy (base := base) (ctr := ctr) (loadBE := loadBE)
    (calls := calls) replay sites done.2.2
  have safe := equal.memorySafety _ _ _ entry done
  have correct := equal.reference s canonical _ entry done
  refine ⟨_, _, native, done, ran, by rw [length]; exact bound, kept, correct.1, correct.2, ?_, safe.2.1, readable, ?_⟩
  · intro event present
    have observed := List.mem_map_of_mem (f := observedAccessEvent) present
    rw [access] at observed
    obtain ⟨e, seen, same⟩ := List.mem_map.mp observed
    rw [← same]
    let allowed := safe.1 e seen
    refine ⟨?_, ?_, fun _ bad => bad, fun _ bad => bad⟩
    · intro p h
      rcases h with ⟨i, width, rfl⟩ | ⟨a, n, atAddr, i, width, rfl⟩
      · exact fetch _ (allowed.2.1 i width).1
      · exact read _ (allowed.2.2.1 a n atAddr i width).1
    · rintro p ⟨a, n, atAddr, i, width, rfl⟩
      exact write _ (allowed.2.2.2 a n atAddr i width).1

  · rw [low, ret]
    rfl

end Discv5.PacketDecode.ARM64
