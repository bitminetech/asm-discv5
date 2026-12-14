import ImportedProofs.Discv5ENRDecode.X86Root

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Bucket.X86_64 (writeN_outside)
open Rlp.Reference (Record)

def localWrite (s : Cpu) (m : Mem) (slot : Nat) (value : Val) : Mem :=
  m.writeSize .q (localBase s + BitVec.ofNat 64 slot) value

variable {a : Authority} {s t : Cpu} {m : Mem} {rows : Array Record}

theorem TableRights.local_word (g : TableRights s a) (m : Mem) {slot j : Nat}
    (fit : slot + 8 ≤ 56) (bound : j + 8 ≤ 9624) (value : Val) :
    (localWrite s m slot value).readSize .q (itemsPtr s + BitVec.ofNat 64 j) =
      m.readSize .q (itemsPtr s + BitVec.ofNat 64 j) := by
  apply Mem.readN_congr
  intro i inside
  change i < 8 at inside
  apply writeN_outside
  intro k hk
  change k < 8 at hk
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact g.apart _ (by omega) _ (by omega)

theorem Table.local_write (r : Table s m rows) (g : TableRights s a)
    {slot : Nat} (fit : slot + 8 ≤ 56) (value : Val) :
    Table s (localWrite s m slot value) rows := by
  refine ⟨(g.local_word m fit (j := 8) (by decide) value).trans r.start,
    (g.local_word m fit (j := 16) (by decide) value).trans r.count, r.bound, ?_⟩
  intro i inside
  have bound := r.bound
  have row := r.row i inside
  have word (j : Nat) (hj : j ≤ 24) :
      (localWrite s m slot value).readSize .q (rowPtr s i + BitVec.ofNat 64 j) =
        m.readSize .q (rowPtr s i + BitVec.ofNat 64 j) := by
    rw [rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact g.local_word _ fit (by omega) value
  have start := word 0 (by decide)
  simp at start
  exact ⟨start.trans row.kind, (word 8 (by decide)).trans row.offset,
    (word 16 (by decide)).trans row.length, (word 24 (by decide)).trans row.items⟩

theorem local_saved_word (s : Cpu) (m : Mem) {slot j : Nat}
    (fit : slot + 8 ≤ 56) (bound : j + 8 ≤ 56) (value : Val) :
    (localWrite s m slot value).readSize .q (savedBase s + BitVec.ofNat 64 j) =
      m.readSize .q (savedBase s + BitVec.ofNat 64 j) := by
  apply Mem.readN_congr
  intro i inside
  change i < 8 at inside
  apply writeN_outside
  intro k hk
  change k < 8 at hk
  have start : savedBase s = localBase s + 56#64 := by
    rw [savedBase, localBase]
    bv_omega
  rw [start, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro eq
  have equalWords : BitVec.ofNat 64 (56 + (j + i)) = BitVec.ofNat 64 (slot + k) := by
    have cancel (x y z : Val) (same : x + y = x + z) : y = z := by bv_omega
    exact cancel _ _ _ eq
  have same := congrArg BitVec.toNat equalWords
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem Frame.local_write {u : Cpu} (f : Frame s t) (live : u.ms = none)
    (stack : u.regs.get .rsp = t.regs.get .rsp) {slot : Nat} {value : Val}
    (fit : slot + 8 ≤ 56) (memory : u.mem = localWrite s t.mem slot value) : Frame s u := by
  refine ⟨live, stack.trans f.stack, ?_, ?_⟩
  · have last := local_saved_word s t.mem fit (j := 48) (by decide) value
    rw [show savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp by
      rw [savedBase]; exact BitVec.sub_add_cancel _ _] at last
    rw [memory]; exact last.trans f.link
  · intro i
    have fits : ∀ k : Fin 6, savedOffset k + 8 ≤ 56 := by decide +kernel
    rw [memory]
    exact (local_saved_word _ _ fit (fits i) _).trans (f.saved i)

end Discv5.ENRDecode.X86_64
