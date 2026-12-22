import Proofs.Discv5IDVerifyX86SupplierRanges
import Proofs.Discv5IDVerifyX86TraceFrames

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Observation observe continuation)
open Discv5.IDVerify.Supplier.X86_64 (fullFamily image_fits image_address routineOffset)

def InstructionObservation.pc : InstructionObservation → Val
  | .inl e => e.1
  | .inr e => e.fetch

/-- A linked code byte, expressed relative to its actual load address. -/
def ImagePC (base : Val) (extent : Nat) (pc : Val) : Prop :=
  ∃ off < extent, pc = base + BitVec.ofNat 64 off

private theorem image_pc {base pc : Val} {extent : Nat}
    (inside : (pc - base).toNat < extent) : ImagePC base extent pc :=
  ⟨_, inside, by bv_omega⟩

private theorem decoded_positive {decoder : Array UInt8 → Option Instr}
    {limit start : Nat} {chunks : List (Array UInt8)} {sites : List (Nat × Instr)} {off : Nat} {i : Instr}
    (decoded : Crypto.Keccak256.decodeSequence decoder Instr.len limit start chunks = some sites)
    (member : (off, i) ∈ sites) : 0 < i.len := by
  induction chunks generalizing start sites with
  | nil =>
    by_cases finished : start = limit
    · simp [Crypto.Keccak256.decodeSequence, finished] at decoded
      subst sites
      simp at member
    · simp [Crypto.Keccak256.decodeSequence, finished] at decoded
  | cons head tail ih =>
    cases op : decoder head with
    | none => simp [Crypto.Keccak256.decodeSequence, op] at decoded
    | some current =>
      by_cases sized : 0 < current.len ∧ current.len = head.size
      · have progress : 0 < head.size := sized.2 ▸ sized.1
        cases later : Crypto.Keccak256.decodeSequence decoder Instr.len limit (start + head.size) tail with
        | none => simp [Crypto.Keccak256.decodeSequence, op, sized.2, progress, later] at decoded
        | some rest =>
          have list : (start, current) :: rest = sites := by
            simpa [Crypto.Keccak256.decodeSequence, op, sized.2, progress, later, guard] using decoded
          subst sites
          rcases List.mem_cons.mp member with first | remains
          · rw [(Prod.mk.inj first).2]
            exact sized.1
          · exact ih later remains
      · simp [Crypto.Keccak256.decodeSequence, op, sized, guard] at decoded


open private decoded_extent from Proofs.X86_64.FieldReplay
open private decoded from Proofs.X86_64.FieldReplay

private theorem linked_fetch_pc {decoder : Array UInt8 → Option Instr}
    {chunks : List (Array UInt8)} {base : Val} {s : Cpu} {i : Instr}
    (fetched : Crypto.X86_64.FieldReplay.fetch decoder chunks base s = some i) :
    ImagePC base (byteLength chunks) s.rip := by
  let off := (s.rip - base).toNat
  change (Crypto.X86_64.FieldReplay.decodeAt decoder chunks off).bind _ = _ at fetched
  obtain ⟨expected, atSite, _⟩ := Option.bind_eq_some_iff.mp fetched
  have room := decoded_extent atSite
  unfold Crypto.X86_64.FieldReplay.decodeAt Crypto.Keccak256.instructionAt at atSite
  obtain ⟨seen, scanned, lookup⟩ := Option.bind_eq_some_iff.mp atSite
  obtain ⟨entry, picked, concludes⟩ := Option.bind_eq_some_iff.mp lookup
  have same : entry = (off, expected) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj concludes)
  have present := List.mem_of_find?_eq_some picked
  rw [same] at present
  have positive := decoded_positive scanned present
  exact image_pc (by omega)

private theorem linked_pc {which : Type} {f : Family which} {authority : Authority} {outer : BorrowScope}
    {env : Environment outer} {tick : Nat} {s out : Cpu} {events : List Event}
    (ran : LinkedSchedule f authority env tick s events out) :
    ∀ e ∈ events, ∃ part, ImagePC (f.address part) (byteLength (f.bytes part)) e.1 := by
  induction ran with
  | nil => simp
  | @step tick s out part i suffix data live fetched form observed grants rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact ⟨part, linked_fetch_pc (s := {s with mem := env.memory tick s}) fetched⟩
    · exact ih e after

private theorem copy_pc {base stop : Val} {outer : BorrowScope} {env : Environment outer}
    {tick : Nat} {s out : Cpu} {events : List Observation}
    (ran : CopySchedule env base stop tick s events out) :
    ∀ e ∈ events, ImagePC base Discv5.Copy.Image.x86_64.length e.fetch := by
  induction ran with
  | done => simp
  | @next tick s out i tail live running fetched rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · unfold Discv5.Copy.X86_64.fetch at fetched
      change (if (s.rip - base).toNat ∈ Discv5.Copy.X86_64.offsets then _ else none) = some i at fetched
      split at fetched
      · rename_i offset
        have shape : (s.rip - base).toNat < Discv5.Copy.Image.x86_64.length := by
          have bounded : Discv5.Copy.X86_64.offsets.all
              (fun n => decide (n < Discv5.Copy.Image.x86_64.length)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp bounded _ offset)
        have pc : (observe {s with mem := env.memory tick s} i).fetch = s.rip := by
          unfold observe
          split <;> (try split) <;> rfl
        rw [pc]
        exact image_pc shape
      · contradiction
    · exact ih e after

private theorem hash_local_pc {base : Val} {outer : BorrowScope} {env : Environment outer}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (ran : Discv5.Hash.X86_64.LocalSchedule base env tick s events out) :
    ∀ e ∈ events, ImagePC base Discv5.Hash.X86_64.extent e.1 := by
  induction ran with
  | done => simp
  | @step tick s next out i data tail fetched executed observed frame race rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · unfold Discv5.Hash.X86_64.fetch at fetched
      change (if (s.rip - base).toNat ∈ Discv5.Hash.X86_64.offsets then _ else none) = some i at fetched
      split at fetched
      · rename_i offset
        have bounded : Discv5.Hash.X86_64.offsets.all
            (fun n => decide (n < Discv5.Hash.X86_64.extent)) = true := by decide +kernel
        exact image_pc (of_decide_eq_true (List.all_eq_true.mp bounded _ offset))
      · contradiction
    · exact ih e after

private theorem sha_pc {base : Val} {outer : BorrowScope} {env : Environment outer}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (ran : Crypto.X86_64.ScheduledExecution base env tick s events out) :
    ∀ e ∈ events, ImagePC base Crypto.X86_64.codeEnd e.1 := by
  induction ran with
  | nil => simp
  | @cons tick s next out i data tail fetched executed observed frame race rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · unfold Crypto.X86_64.fetch at fetched
      obtain ⟨_, granted, _⟩ := Option.bind_eq_some_iff.mp fetched
      have inside : (s.rip - base).toNat < Crypto.X86_64.codeEnd := by
        by_contra invalid
        simp [guard] at granted
        exact invalid granted
      exact image_pc inside
    · exact ih e after

/-- The outer return address lies in the caller's code, outside every
image executed by the wrapper on the SHA route. -/
structure ContinuationApart (base sha : Val) (layout : LinkLayout) (stop : Val) : Prop where
  wrapper : ¬ImagePC base (byteLength (chunks layout)) stop
  copy : ¬ImagePC (base - 0x13b0#64) Discv5.Copy.Image.x86_64.length stop
  hash : ¬ImagePC (hashAddress layout base) Discv5.Hash.X86_64.extent stop
  shaCode : ¬ImagePC sha Crypto.X86_64.codeEnd stop
  verify : ¬ImagePC (base + BitVec.ofInt 64 (verifyOffset layout)) 0x1998 stop

private theorem wrapper_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha stop : Val} {layout : LinkLayout} {authority : Authority} {tick : Nat}
    {s out : Cpu} {events : List Event}
    (apart : ContinuationApart base sha layout stop)
    (ran : LinkedSchedule (family base layout) authority env tick s events out) :
    ∀ e ∈ events, e.1 ≠ stop := by
  intro e seen eq
  obtain ⟨_, inImage⟩ := linked_pc ran e seen
  exact apart.wrapper (eq ▸ inImage)

private theorem copy_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha stop : Val} {layout : LinkLayout} {authority : Authority} {piece : Piece}
    {tick next : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (apart : ContinuationApart base sha layout stop)
    (report : CopyObserves env base layout authority piece tick next s out trace) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  obtain ⟨mem, body, setup, copy, rfl, _, _, _⟩ := report
  intro e seen eq
  rcases List.mem_append.mp seen with wrapperMember | child
  · obtain ⟨event, listed, rfl⟩ := List.mem_map.mp wrapperMember
    exact wrapper_earliest apart setup event listed eq
  · obtain ⟨event, listed, rfl⟩ := List.mem_map.mp child
    have pc := copy_pc copy event listed
    have atCopy : (piece.edge.enter layout base (execute piece.setup s)).rip = base - 0x13b0#64 := by
      cases piece <;> change base + BitVec.ofInt 64 (-0x13b0) = base - 0x13b0#64 <;> bv_omega
    exact apart.copy (eq ▸ (atCopy ▸ pc))

private theorem hash_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha keccak stop : Val} {layout : LinkLayout} {authority : Authority}
    {shaWord keccakWord : UInt32} {tick next : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (apart : ContinuationApart base sha layout stop)
    (report : HashObserves env base layout authority sha keccak shaWord keccakWord tick next s out trace) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  obtain ⟨_, _, _, _, setup, body, _, rfl, _, _, selected, _, _⟩ := report
  obtain ⟨_, _, _, prepared, _, beforeChild, child, suffix⟩ := body.witness
  intro e seen eq
  obtain ⟨event, listed, rfl⟩ := List.mem_map.mp seen
  simp only [Discv5.Hash.X86_64.allEvents, List.mem_append] at listed
  rcases listed with wrapper | (first | middle) | last
  · exact wrapper_earliest apart setup event wrapper eq
  · exact apart.hash (eq ▸ hash_local_pc beforeChild event first)
  · cases child with
    | sha _ ran => exact apart.shaCode (eq ▸ sha_pc ran event middle)
    | keccak nonSHA _ => exact nonSHA (prepared.choice.trans selected)
  · exact apart.hash (eq ▸ hash_local_pc suffix event last)

private theorem verify_earliest {outer : BorrowScope} {env : Environment outer}
    {base sha stop : Val} {layout : LinkLayout} {caller verifier : Authority}
    {tick : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (apart : ContinuationApart base sha layout stop)
    (report : VerifyObserves env base layout caller verifier tick s out trace) :
    ∀ e ∈ trace, e.pc ≠ stop := by
  obtain ⟨_, _, _, _, args, branch, body, tail, rfl, _, _⟩ := report
  intro e seen eq
  obtain ⟨event, listed, rfl⟩ := List.mem_map.mp seen
  simp only [verifierSetupTrace, List.mem_append] at listed
  rcases listed with (((setup | call) | child) | leave)
  · exact wrapper_earliest apart args event setup eq
  · exact wrapper_earliest apart branch event call eq
  · obtain ⟨part, off, fits, pc⟩ := linked_pc body event child
    have extent := image_fits (verifierCall layout base (execute verifySetup s)).rip part
    rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add] at pc
    exact apart.verify ⟨routineOffset part + off, by omega, eq.symm.trans pc⟩
  · exact wrapper_earliest apart tail event leave eq

theorem ObservedInvocation.first_return {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller verifier : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial final : Cpu} {trace : List InstructionObservation}
    (run : ObservedInvocation env base layout caller verifier sha keccak shaWord keccakWord tick initial final trace)
    (apart : ContinuationApart base sha layout (Verify.returnPC initial)) :
    final.rip = Verify.returnPC initial ∧ ∀ e ∈ trace, e.pc ≠ Verify.returnPC initial := by
  refine ⟨run.result.pc, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, c, e, r, h, v, rfl⟩ := run.stages
  intro event seen
  simp only [List.mem_append] at seen
  rcases seen with ((((domain | challenge) | ephemeral) | destination) | hash) | verify
  · exact copy_earliest apart d event domain
  · exact copy_earliest apart c event challenge
  · exact copy_earliest apart e event ephemeral
  · exact copy_earliest apart r event destination
  · exact hash_earliest apart h event hash
  · exact verify_earliest apart v event verify

end Discv5.IDVerify.X86_64
