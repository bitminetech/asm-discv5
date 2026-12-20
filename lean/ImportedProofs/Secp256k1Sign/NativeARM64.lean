import ImportedProofs.Secp256k1Sign.CallARM64
import Proofs.Discv5IDVerifyARM64Native

namespace Discv5.IDSign.ARM64
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
open Arm64
open Discv5.IDVerify.ARM64 (FetchedTrace BoundedTrace)
def program (base : Address) (layout : LinkLayout) : Program := image layout base

def hashShaOffset : LinkLayout → BitVec 64
  | .unixRunner => 19360
  | .linuxNode => 20768
  | .macosNode => 21392
  | .windows => -17888

def hashShaAddress (layout : LinkLayout) (base : BitVec 64) : BitVec 64 :=
  hashAddress base + hashShaOffset layout

def hashKeccakAddress (layout : LinkLayout) (base : BitVec 64) : BitVec 64 :=
  hashShaAddress layout base + 896

def hashCalls : LinkLayout → Discv5.Hash.ARM64.CallWords
  | .unixRunner => ⟨0x97ffff5e, 0x940012d2, 0x940013b0⟩
  | .linuxNode => ⟨0x97ffff5e, 0x94001432, 0x94001510⟩
  | .macosNode => ⟨0x97ffff5e, 0x940014ce, 0x940015ac⟩
  | .windows => ⟨0x97ffff5e, 0x97ffee72, 0x97ffef50⟩

theorem hash_links (layout : LinkLayout) :
    decode (hashCalls layout).copy = some (.bl (-648)) ∧
    decode (hashCalls layout).sha = some (.bl (hashShaOffset layout - 88)) ∧
    decode (hashCalls layout).keccak = some (.bl (hashShaOffset layout + 896 - 96)) := by
  cases layout <;> decide +kernel

open Crypto.P256.ModPow.ARM64 (SystemFrame)

theorem call_platform (layout : LinkLayout) (base : BitVec 64) (call : Call) (s : State) :
    SystemFrame s (Call.child layout base call s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro reg keep
  have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
  subst reg
  rfl



open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Discv5.Imported
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem safe_service : evalSvc noSyscalls = noSyscalls := by
  funext s
  cases s
  simp [evalSvc, noSyscalls, State.setStatus]

private theorem loaded_instruction {base : BitVec 64} {layout : LinkLayout} {s : State}
    {offset : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op)
    (bound : offset < 2 ^ 64) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem) :
    (program base layout).fetchMem s.mem s.pc = some op := by
  have index : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have decoded : (image layout base).fetch s.pc = some op := by
    change ((image layout base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  exact loaded_fetch_of_fetch loaded decoded

theorem hash_reference (input : Input) :
    Discv5.Hash.reference 0 input.preimage = (0, input.digest) := by
  change (0, Crypto.Reference.digest input.preimage) = _
  rw [linked_digest]

set_option maxHeartbeats 2000000 in
theorem hash_completion {base : BitVec 64} {layout : LinkLayout} {s out : State}
    {seen : Discv5.Hash.ARM64.CallTrace} (input : Input)
    (entry : Discv5.Hash.ARM64.Entry (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) s)
    (run : Discv5.Hash.ARM64.Completed (hashAddress base) (copyAddress base)
      (hashShaAddress layout base) (hashKeccakAddress layout base) (hashCalls layout) s out seen)
    (selector : Discv5.Hash.ARM64.selector s = 0) (message : Discv5.Hash.ARM64.input s = input.preimage) :
    out.pc = s.readReg64 .lr ∧ ModeledCPUABI s out ∧ out.readReg64 .x0 = 0 ∧
      memoryBytes32 out.mem (Discv5.Hash.ARM64.digestAddress s) = input.digest.map UInt8.toBitVec := by
  have abi := _root_.ARM64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ entry run
  have digest := _root_.ARM64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ entry run
  change out.readReg64 .x0 = BitVec.ofNat 64
      (Discv5.Hash.reference (Discv5.Hash.ARM64.selector s) (Discv5.Hash.ARM64.input s)).1 ∧
    memoryBytes32 out.mem (Discv5.Hash.ARM64.digestAddress s) =
      (Discv5.Hash.reference (Discv5.Hash.ARM64.selector s)
        (Discv5.Hash.ARM64.input s)).2.map UInt8.toBitVec at digest
  rw [selector, message, hash_reference] at digest
  exact ⟨abi.1, abi.2, digest.1, digest.2⟩

theorem wrapper_eval (base : BitVec 64) (layout : LinkLayout) (op : Instr) (s : State) :
    (program base layout).evalInst op s = execInstWithSvc noSyscalls op s := by
  change execInstWithSvc (evalSvc noSyscalls) op s = _
  rw [safe_service]

theorem linked_trace {Image : Type} {images : Image → Program} {base : BitVec 64} {layout : LinkLayout}
    {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution images s events t) : FetchedTrace (program base layout) s events t := by
  induction run with
  | nil => exact .nil _
  | @step first last op routine rest allowed live checked fetched tail ih =>
    have raw : (program base layout).fetchMem first.mem first.pc = some op := by
      unfold Program.fetchMem at fetched ⊢
      change (if false then none else _) = some op
      simp only [Bool.false_eq_true, if_false]
      split at fetched
      · contradiction
      · exact fetched
    exact .cons allowed live raw ((wrapper_eval base layout op first).symm ▸ ih)

private theorem replay_length {p : Program} {s t : State} {ops : List Instr}
    {events : List InstructionObservation} (trace : Crypto.Poly1305.ARM64.Replay p s ops events t) :
    events.length = ops.length := by
  induction trace <;> simp_all

private theorem ordinary_local (op : Instr) (h : permittedInstruction op = true) :
    Crypto.Poly1305.ARM64.localInstruction op = true := by
  cases op <;> simp_all [permittedInstruction, Crypto.Poly1305.ARM64.localInstruction]

theorem hash_fetched_trace {base native : BitVec 64} {layout : LinkLayout}
    {calls : Discv5.Hash.ARM64.CallWords} {s t : State} {events : List InstructionObservation}
    (run : Discv5.Hash.ARM64.FetchedPath (Discv5.Hash.ARM64.program native calls) s events t) :
    FetchedTrace (program base layout) s events t := by
  induction run with
  | nil => exact .nil _
  | @step first last op rest allowed live fetched tail ih =>
    have raw : (program base layout).fetchMem first.mem first.pc = some op := fetched
    have operation : Operation op := by
      cases allowed with
      | call d => exact .call d
      | permitted ordinary => exact .localStep (ordinary_local _ ordinary)
    exact .cons operation live raw ((wrapper_eval base layout op first).symm ▸ ih)

theorem copy_fetched_trace {base : BitVec 64} {layout : LinkLayout} {s t : State}
    {events : List Discv5.Copy.ARM64.Observation} (entry : Discv5.Copy.ARM64.Entry s)
    (run : Discv5.Copy.ARM64.Completed s t events) :
    ∃ trace, FetchedTrace (program base layout) s trace t ∧
      trace.map observedAccessEvent = events.map Discv5.Hash.ARM64.copyAccessEvent := by
  have a := (_root_.ARM64.discv5_copy.equal.effects _ _ _ entry run).2
  obtain ⟨trace, native, obs⟩ := Discv5.Hash.ARM64.copy_fetchedPath
    (base := base) (calls := hashCalls layout) run.1 a run.2.2
  exact ⟨trace, hash_fetched_trace native, obs⟩

set_option maxRecDepth 12000

private theorem fetch_range {p : Program} {a : BitVec 64} {op : Instr}
    (valid : (⟨p.base, p.code.length⟩ : Region).Valid) (fetched : p.fetch a = some op) :
    ∀ j < 4, (⟨p.base, p.code.length⟩ : Region).Contains (a + BitVec.ofNat 64 j) := by
  let off := (a - p.base).toNat
  have fits : off + 4 ≤ p.code.length := by
    unfold Program.fetch Program.readWordOff at fetched
    change (if (p.externAt? a).isSome then none else (if off % 4 ≠ 0 then none else
      match p.code.drop off with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none).bind decode) = _ at fetched
    split at fetched
    · contradiction
    · split at fetched
      · contradiction
      · split at fetched
        · rename_i b0 b1 b2 b3 rest tail
          have len := congrArg List.length tail
          simp only [List.length_drop, List.length_cons] at len
          omega
        · contradiction
  have rel : p.base + BitVec.ofNat 64 off = a := by
    change p.base + BitVec.ofNat 64 (a - p.base).toNat = a
    rw [BitVec.ofNat_toNat]
    bv_omega
  intro j hj
  rw [← rel, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change off + j < p.code.length; omega)

private theorem replay_fetch {p : Program} {s t : State} {ops : List Instr}
    {events : List InstructionObservation} (trace : Crypto.Poly1305.ARM64.Replay p s ops events t)
    (valid : (⟨p.base, p.code.length⟩ : Region).Valid) :
    ∀ event ∈ events, ∀ j < 4, (⟨p.base, p.code.length⟩ : Region).Contains
      (event.pc + BitVec.ofNat 64 j) := by
  induction trace with
  | nil => simp
  | step running checked fetched later ih =>
    intro e member j hj
    rcases List.mem_cons.mp member with rfl | h
    · exact fetch_range valid checked j hj
    · exact ih e h j hj

private theorem replay_events {p : Program} {s t : State} {ops : List Instr}
    {events : List InstructionObservation} (run : Crypto.Poly1305.ARM64.Replay p s ops events t) :
    events = decodedEvents ops s := by
  induction run with
  | nil => rfl
  | step running decoded fetched later ih =>
    rw [decodedEvents]
    exact congrArg (List.cons _) ih

theorem observed_call_access {scope : BorrowScope} (event : InstructionObservation)
    (fetch : ∀ j < 4, scope.protected (event.pc + BitVec.ofNat 64 j))
    (data : ∀ item ∈ event.accesses, ∀ j < item.bytes,
      scope.exclusive (item.address + BitVec.ofNat 64 j)) :
    CallAccess scope (observedAccessEvent event) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p reading
    rcases reading with ⟨i, hi, rfl⟩ | ⟨item, present, _, i, hi, rfl⟩
    · exact fetch i hi
    · exact .inr (data item present i hi)
  · intro p writing
    rcases writing with ⟨item, present, _, i, hi, rfl⟩
    exact data item present i hi

theorem fragment_trace {base : BitVec 64} {layout : LinkLayout} {s : State}
    {offset : Nat} {ops : List Instr}
    (checked : checkStraightLine (image layout) offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    FetchedTrace (program base layout) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded live
  have replay : Crypto.Poly1305.ARM64.Replay (image layout base) s ops events (runDecoded ops s) := run
  have permitted := checkStraightLine_permitted (image := image layout) (off := offset) (code := ops) checked
  exact (replay_events replay) ▸ linked_trace
    (replay_linked (imageAt := fun (_ : Unit) => image layout base) (routine := ()) replay permitted)

theorem single_trace {base : BitVec 64} {layout : LinkLayout} {s : State} {offset : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op)
    (bound : offset < 2 ^ 64) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem) (live : s.status = .Running)
    (allowed : Operation op) :
    FetchedTrace (program base layout) s [instructionObservation op s] (runDecoded [op] s) := by
  have fetched := loaded_instruction checked bound pc loaded
  exact .cons allowed live fetched ((wrapper_eval base layout op s).symm ▸ .nil _)

theorem call_trace {base : BitVec 64} {layout : LinkLayout} {s : State}
    (call : Call) (pc : s.pc = base + BitVec.ofNat 64 call.offset)
    (loaded : (image layout base).CodeLoaded s.mem) (live : s.status = .Running) :
    FetchedTrace (program base layout) s [instructionObservation (call.instruction layout) s]
      (call.child layout base s) := by
  rw [← call_effect layout call base s pc]
  exact single_trace (call_decoded layout call) (by cases call <;> decide +kernel) pc loaded live (.call _)

private theorem codeRegionValid {p : Program} {m : Memory}
    (loaded : p.CodeLoaded m) : (⟨p.base, p.code.length⟩ : Region).Valid :=
  (codeLoaded_iff.mp loaded).2.1

private theorem wrapper_program_span (layout : LinkLayout) (base : BitVec 64) :
    (⟨(image layout base).base, (image layout base).code.length⟩ : Region) = ⟨base, 184⟩ := by
  cases layout <;> rfl

set_option maxHeartbeats 1000000 in
theorem fragment_bound {base : BitVec 64} {layout : LinkLayout} {s : State}
    {offset : Nat} {ops : List Instr} {scope : BorrowScope}
    (checked : checkStraightLine (image layout) offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running)
    (inside : ∀ p, (⟨base, 184⟩ : Region).Contains p → scope.protected p)
    (data : ∀ event ∈ decodedEvents ops s, ∀ item ∈ event.accesses, ∀ j < item.bytes,
      scope.exclusive (item.address + BitVec.ofNat 64 j)) :
    BoundedTrace (program base layout) s (runDecoded ops s) ops.length scope := by
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded live
  let imageRegion : Region := ⟨(image layout base).base, (image layout base).code.length⟩
  have eq : imageRegion = ⟨base, 184⟩ := wrapper_program_span layout base
  have held : ∀ p, imageRegion.Contains p → scope.protected p :=
    fun p hp => inside p ((congrArg (fun r : Region => r.Contains p) eq).mp hp)
  have permitted : ops.all Crypto.Poly1305.ARM64.localInstruction = true :=
    checkStraightLine_permitted (image := image layout) (off := offset) (code := ops) checked
  have replay : Crypto.Poly1305.ARM64.Replay (image layout base) s ops events (runDecoded ops s) := run
  have regionValid := codeRegionValid (p := image layout base) loaded
  have checkedNative : FetchedTrace (program base layout) s events (runDecoded ops s) :=
    linked_trace (replay_linked (imageAt := fun (_ : Unit) => image layout base)
      (routine := ()) replay permitted)
  have count : events.length ≤ ops.length := (replay_length replay).le
  refine ⟨events, checkedNative, count, ?_⟩
  intro event present
  exact observed_call_access event
    (fun j hj => held _ (replay_fetch replay regionValid event present j hj))
    (data event ((replay_events replay) ▸ present))

theorem single_bound {base : BitVec 64} {layout : LinkLayout} {s : State} {scope : BorrowScope}
    {offset : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op)
    (bound : offset < 2 ^ 64) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem) (live : s.status = .Running)
    (fetch : ∀ j < 4, scope.protected (s.pc + BitVec.ofNat 64 j))
    (allowed : Operation op) (noData : dataAccesses op s = []) :
    BoundedTrace (program base layout) s (runDecoded [op] s) 1 scope := by
  have fetched := loaded_instruction checked bound pc loaded
  have eval : (program base layout).evalInst op s = runDecoded [op] s :=
    wrapper_eval base layout op s
  refine ⟨[_], .cons allowed live fetched (eval.symm ▸ .nil _), Nat.le_refl 1, ?_⟩
  intro e present
  rcases List.mem_singleton.mp present with rfl
  apply observed_call_access _ fetch
  intro item member
  change item ∈ dataAccesses op s at member
  rw [noData] at member
  contradiction

theorem call_bound {base : BitVec 64} {layout : LinkLayout} {s : State} {scope : BorrowScope}
    (call : Call) (pc : s.pc = base + BitVec.ofNat 64 call.offset)
    (loaded : (image layout base).CodeLoaded s.mem) (live : s.status = .Running)
    (fetch : ∀ j < 4, scope.protected (s.pc + BitVec.ofNat 64 j)) :
    BoundedTrace (program base layout) s (call.child layout base s) 1 scope := by
  rw [← call_effect layout call base s pc]
  exact single_bound (call_decoded layout call) (by cases call <;> decide +kernel) pc loaded live fetch (.call _) rfl

theorem copy_bound {base : BitVec 64} {layout : LinkLayout} {s t : State} {scope : BorrowScope}
    {events : List Discv5.Copy.ARM64.Observation} (entry : Discv5.Copy.ARM64.Entry s)
    (run : Discv5.Copy.ARM64.Completed s t events) (count : events.length ≤ n)
    (code : ∀ p, (⟨s.pc, 48⟩ : Region).Contains p → scope.protected p)
    (source : ∀ p, (⟨Discv5.Copy.ARM64.source s, Discv5.Copy.ARM64.size s⟩ : Region).Contains p →
      scope.protected p)
    (destination : ∀ p, (⟨Discv5.Copy.ARM64.destination s, Discv5.Copy.ARM64.size s⟩ : Region).Contains p →
      scope.exclusive p) :
    BoundedTrace (program base layout) s t n scope := by
  obtain ⟨trace, native, observed⟩ := copy_fetched_trace entry run
  have length := congrArg List.length observed
  simp only [List.length_map] at length
  refine ⟨trace, native, length ▸ count, ?_⟩
  intro e h
  have event : observedAccessEvent e ∈ trace.map observedAccessEvent := List.mem_map_of_mem h
  rw [observed] at event
  obtain ⟨original, present, same⟩ := List.mem_map.mp event
  rw [← same]
  obtain ⟨_, fetch, read, write⟩ := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ entry run).1 original present
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p reads
    rcases reads with ⟨i, fits, rfl⟩ | ⟨a, w, access, i, fits, rfl⟩
    · exact code _ (Discv5.Hash.ARM64.region_of_within (⟨s.pc, 48⟩ : Region)
        entry.codeValid (fetch i fits).1)
    · exact source _ (Discv5.Hash.ARM64.region_of_within
        (⟨Discv5.Copy.ARM64.source s, Discv5.Copy.ARM64.size s⟩ : Region)
        entry.sourceValid (read a w access i fits).1)
  · intro p writes
    rcases writes with ⟨a, w, access, i, fits, rfl⟩
    exact destination _ (Discv5.Hash.ARM64.region_of_within
      (⟨Discv5.Copy.ARM64.destination s, Discv5.Copy.ARM64.size s⟩ : Region)
      entry.outputValid (write a w access i fits).1)

end Discv5.IDSign.ARM64
