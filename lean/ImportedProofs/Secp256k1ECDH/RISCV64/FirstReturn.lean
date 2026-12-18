import ImportedProofs.Secp256k1ECDH.RISCV64.Geometry

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay Images)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def paddedImage {I : Type} (f : Images I) (i : I) : Region :=
  ⟨f.address i, byteLength (f.bytes i) + 2⟩

theorem replay_first_fetch {I : Type} {f : Images I} {s t : CPU} {events : List (List Access)} {link : Addr}
    (run : Replay f s events t) (extent : ∀ i, (paddedImage f i).Valid)
    (apart : ∀ i, ¬(paddedImage f i).Contains link) :
    ∀ group ∈ events, ∀ n, group.head? ≠ some (.fetch link n) := by
  induction run with
  | nil => simp
  | @step s t i op tail fetched allowed rest ih =>
    intro group hit n early
    rcases List.mem_cons.mp hit with rfl | occurs
    · rw [Crypto.RISCV64.Linked.fetch_head, List.head?_cons] at early
      have eq := (Access.fetch.inj (Option.some.inj early)).1
      unfold Images.fetch at fetched
      obtain ⟨decoded, native, _⟩ := Option.bind_eq_some_iff.mp fetched
      have fit := f.decode_extent native
      apply apart i
      rw [← eq, show s.pc = f.address i + BitVec.ofNat 64 (s.pc - f.address i).toNat by
        rw [BitVec.ofNat_toNat]
        bv_omega]
      exact caller_region_contains_offset _ (extent i) _
        (by change _ < byteLength (f.bytes i) + 2; omega)
    · exact ih _ occurs _ early

def Before (link : Addr) (events : List (List Access)) : Prop :=
  ∀ group ∈ events, ∀ n, group.head? ≠ some (.fetch link n)

theorem Before.append {link : Addr} {xs ys} (a : Before link xs) (b : Before link ys) :
    Before link (xs ++ ys) := by
  intro e hit
  exact (List.mem_append.mp hit).elim (a e) (b e)

theorem Entry.before_return {s u v : CPU} {events : List (List Access)} {link : Addr}
    (h : Entry s) (run : Replay (images s.pc) u events v)
    (outside : ¬ (linked s).Contains link) : Before link events :=
  replay_first_fetch run (fun i => (h.routineBound i).1)
    (fun i hit => outside ((h.routineBound i).2 _ hit))

theorem Entry.part_before {s u v : CPU} {events : List (List Access)} {link : Addr}
    {offset : Nat} {bytes : List (Array UInt8)}
    (h : Entry s) (run : Replay (part (s.pc + BitVec.ofNat 64 offset) bytes) u events v)
    (fits : offset + (byteLength bytes + 2) ≤ 0x28e8)
    (outside : ¬ (linked s).Contains link) : Before link events := by
  have valid := h.imageRead.extent
  exact replay_first_fetch run (fun _ => regionSlice_valid (linked s) offset _ valid fits)
    (fun _ hit => outside (regionSlice_inside (linked s) offset _ valid fits link hit))

end Discv5.Imported.Secp256k1ECDH.RISCV64
