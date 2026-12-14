import ImportedProofs.Discv5ENRDecode.X86Parsed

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

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

def OutsideParse (base : Val) (layout : LinkLayout) (s : Cpu) (p : Val) : Prop :=
  ¬(parsePlace base layout s).stack.Contains p ∧ ¬(tableRegion s).Contains p

structure ParseSeparation (base : Val) (layout : LinkLayout) (s : Cpu) : Prop where
  code : ∀ i < 1178, OutsideParse base layout s (base + BitVec.ofNat 64 i)
  saved : ∀ i < 56, OutsideParse base layout s (savedBase s + BitVec.ofNat 64 i)

theorem Parsed.keeps (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (addr : Val) (away : OutsideParse base layout s addr) : u.mem.read addr = t.mem.read addr := by
  rw [p.frame_byte addr away.1 away.2, run.parse_memory, Mem.writeSize, Mem.writeSize,
    writeN_outside, writeN_outside]
  · intro i inside eq
    apply away.2
    rw [eq]
    have fit : i < (tableRegion s).bytes := by
      change i < 8 at inside
      change i < 9624
      omega
    have valid := h.tableValid
    change (itemsPtr s).toNat + 9624 ≤ 2^64 at valid
    change i < 9624 at fit
    change (itemsPtr s).toNat ≤ (itemsPtr s + BitVec.ofNat 64 i).toNat ∧
      (itemsPtr s + BitVec.ofNat 64 i).toNat < (itemsPtr s).toNat + 9624
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : (itemsPtr s).toNat + i < 2^64)]
    omega
  · intro i inside eq
    apply away.1
    rw [eq]
    exact h.placement.2.2.2.2.1 _ (Discv5.Bucket.X86_64.offset_in h.linkValid inside)

theorem Parsed.frame (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (sep : ParseSeparation base layout s) : Frame s u := by
  have regs := p.after run
  have prior := run.frame h.toClearRights h.window h.separateOutput h.separateLink
  have word (j : Nat) (fit : j + 8 ≤ 56) :
      u.mem.readSize .q (savedBase s + BitVec.ofNat 64 j) =
        t.mem.readSize .q (savedBase s + BitVec.ofNat 64 j) := by
    apply Mem.readN_congr
    intro i inside
    change i < 8 at inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact p.keeps run h _ (sep.saved _ (by omega))
  refine ⟨regs.live, regs.stack, ?_, ?_⟩
  · have last := word 48 (by decide)
    rw [show savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp by
      rw [savedBase]; exact BitVec.sub_add_cancel _ _] at last
    exact last.trans prior.link
  · intro i
    have fit : ∀ k : Fin 6, savedOffset k + 8 ≤ 56 := by decide +kernel
    exact (word _ (fit i)).trans (prior.saved i)

theorem Parsed.image (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (sep : ParseSeparation base layout s) : loaded (chunks layout) base u := by
  intro i inside
  have valid := run.image h.toClearRights i inside
  rw [size_eq] at inside
  exact (congrArg UInt8.ofBitVec (p.keeps run h _ (sep.code i inside))).trans valid

end Discv5.ENRDecode.X86_64
