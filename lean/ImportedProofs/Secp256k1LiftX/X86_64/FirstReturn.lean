import ImportedProofs.Secp256k1LiftX.X86_64.WrapperView

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem decode_bound {decode : Array UInt8 → Option Instr} {start : Nat}
    {bytes : List (Array UInt8)} {i : Instr} (decoded : Crypto.X86_64.FieldReplay.decodeAt decode bytes start = some i) :
    start < byteLength bytes := by
  change (do
    let row ← (← Crypto.Keccak256.decodeSequence decode Instr.len (byteLength bytes) 0 bytes).find?
      (fun entry => entry.1 == start)
    pure row.2) = some i at decoded
  obtain ⟨rows, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨row, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : row = (start, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  have fit : ∀ (limit p : Nat) (chunks : List (Array UInt8)) (sites : List (Nat × Instr)),
      Crypto.Keccak256.decodeSequence decode Instr.len limit p chunks = some sites →
      (p ≤ limit ∧ ∀ row ∈ sites, row.1 < limit) := by
    intro limit p chunks
    induction chunks generalizing p with
    | nil =>
      intro sites done
      by_cases eq : p = limit
      · simp [Crypto.Keccak256.decodeSequence, eq] at done
        subst sites
        simp [eq]
      · simp [Crypto.Keccak256.decodeSequence, eq] at done
    | cons head tail ih =>
      intro sites done
      cases code : decode head with
      | none => simp [Crypto.Keccak256.decodeSequence, code] at done
      | some op =>
        by_cases positive : 0 < op.len ∧ op.len = head.size
        · have sizePos : 0 < head.size := positive.2 ▸ positive.1
          cases deeper : Crypto.Keccak256.decodeSequence decode Instr.len limit (p + head.size) tail with
          | none => simp [Crypto.Keccak256.decodeSequence, code, positive, sizePos, guard, deeper] at done
          | some after =>
            have rows : (p, op) :: after = sites := by
              simpa [Crypto.Keccak256.decodeSequence, code, positive, sizePos, guard, deeper] using done
            subst sites
            obtain ⟨extent, others⟩ := ih _ _ deeper
            refine ⟨by omega, ?_⟩
            intro r mem
            rcases List.mem_cons.mp mem with rfl | earlier
            · exact Nat.lt_of_lt_of_le (by omega : p < p + head.size) extent
            · exact others r earlier
        · simp [Crypto.Keccak256.decodeSequence, code, guard, positive] at done
  exact (fit _ _ _ _ scanned).2 _ present

theorem fetch_location {r : Routine} {base : Val} {s : Cpu} {i : Instr}
    (run : fetch r.decoder r.bytes (r.address base) s = some i) :
    ∃ off < byteLength r.bytes, s.rip = base + BitVec.ofNat 64 (r.offset + off) := by
  change (do
    let expected ← Crypto.X86_64.FieldReplay.decodeAt r.decoder r.bytes (s.rip - r.address base).toNat
    r.decoder (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip expected.len)) = some i at run
  obtain ⟨expected, located, _⟩ := Option.bind_eq_some_iff.mp run
  have fits := decode_bound located
  let offset := (s.rip - r.address base).toNat
  have pc : s.rip = base + BitVec.ofNat 64 (r.offset + offset) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.rip = base + BitVec.ofNat 64 r.offset + BitVec.ofNat 64 (s.rip - r.address base).toNat
    rw [BitVec.ofNat_toNat, ← Routine.address]
    bv_omega
  exact ⟨offset, fits, pc⟩

theorem fetch_inside {r : Routine} {base : Val} {s : Cpu} {i : Instr}
    (valid : (linkedImage ({s with rip := base} : Cpu)).Valid)
    (run : fetch r.decoder r.bytes (r.address base) s = some i) :
    (linkedImage ({s with rip := base} : Cpu)).Contains s.rip := by
  obtain ⟨offset, fits, pc⟩ := fetch_location run
  have span := routine_fits r
  rw [pc]
  exact caller_region_contains_offset _ valid _ (by change r.offset + offset < 0x14e8; omega)

theorem Invocation.first_return_events {s out : Cpu} {a b : Authority} {events : List Event}
    (h : Invocation s a) (path : LinkedReplay (family s.rip) b s events out) :
    ∀ event ∈ events, event.1 ≠ returnPC s := by
  let base := s.rip
  have inside (start finish : Cpu) (events : List Event)
      (run : LinkedReplay (family base) b start events finish) :
      ∀ event ∈ events, (linkedImage s).Contains event.1 := by
    induction run with
    | nil => simp
    | @step before after r i events data live fetched form observed grants rest ih =>
      intro e mem
      rcases List.mem_cons.mp mem with rfl | prior
      · exact fetch_inside (r := r) (base := base) (s := before) h.image fetched
      · exact ih e prior
  intro event member eq
  exact h.returnOutside (eq ▸ inside s out events path event member)

end Discv5.Imported.Secp256k1LiftX.X86_64
