import ImportedProofs.Secp256k1Sign.PairedX86_64

namespace Discv5.IDSign.X86_64

open X86
open Crypto.Baseline (BorrowScope Authority)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Observation observe continuation)
open Discv5.IDVerify.X86_64 (CopySchedule digestSetup)
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000

def InstructionObservation.pc : InstructionObservation → Val
  | .inl e => e.1
  | .inr e => e.fetch

/-- A linked code byte, expressed relative to its actual load address. -/
def ImagePC (base : Val) (extent : Nat) (pc : Val) : Prop :=
  ∃ off < extent, pc = base + BitVec.ofNat 64 off

theorem image_pc {base pc : Val} {extent : Nat}
    (inside : (pc - base).toNat < extent) : ImagePC base extent pc :=
  ⟨_, inside, by bv_omega⟩

theorem decoded_positive {decoder : Array UInt8 → Option Instr}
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

theorem linked_fetch_pc {decoder : Array UInt8 → Option Instr}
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

theorem linked_pc {which : Type} {f : Family which} {authority : Authority} {outer : BorrowScope}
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

theorem copy_pc {base stop : Val} {outer : BorrowScope} {env : Environment outer}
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

theorem hash_local_pc {base : Val} {outer : BorrowScope} {env : Environment outer}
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

theorem sha_pc {base : Val} {outer : BorrowScope} {env : Environment outer}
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

theorem field_pc {base : Val} {outer : BorrowScope} {env : Environment outer}
    {chunks : List (Array UInt8)} {authority : Authority} {tick : Nat} {s out : Cpu} {events : List Event}
    (ran : Crypto.X86_64.LocalReplay.ScheduledExecution chunks base authority env tick s events out) :
    ∀ e ∈ events, ImagePC base (byteLength chunks) e.1 := by
  induction ran with
  | nil => simp
  | @step tick s out i events data live fetched form observed grants rest ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact linked_fetch_pc (decoder := Crypto.Kzg.FrMul.X86_64.decodeChunk)
        (s := {s with mem := env.memory tick s}) fetched
    · exact ih e after

end Discv5.IDSign.X86_64
