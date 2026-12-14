import ImportedProofs.Discv5ENRDecode.X86Output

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

open Discv5.Bucket.X86_64 (writeN_outside read_write_word)
open Rlp.Reference (Record)

def outputWrite (s : Cpu) (m : Mem) (slot : Nat) (value : Val) : Mem :=
  m.writeSize .q (outputBase s + BitVec.ofNat 64 slot) value

def localRead (s : Cpu) (m : Mem) (slot : Nat) := m.readSize .q (localBase s + BitVec.ofNat 64 slot)
def outputRead (s : Cpu) (m : Mem) (slot : Nat) := m.readSize .q (outputBase s + BitVec.ofNat 64 slot)

variable {s t : Cpu} {a : Authority} {off j k : Nat} {wire : ByteArray} {m : Mem} {v : Val}
  {rows : Array Record}

theorem local_same (fit : j + 8 ≤ 56) (bound : k + 8 ≤ 56)
    (apart : k + 8 ≤ j ∨ j + 8 ≤ k) :
    localRead s (localWrite s m j v) k = localRead s m k :=
  (changes_word _ _ _).same_word (by omega : j + 8 ≤ 3208) (by omega : k + 8 ≤ 3208) apart

theorem local_self : localRead s (localWrite s m j v) j = v := read_write_word _ _ _

theorem local_output (o : OutputRights s a off wire) (valid : (clearOutput s).Valid) (fit : j + 8 ≤ 56) :
    Unchanged m (localWrite s m j v) (outputBase s) 3208 := by
  apply (changes_word m (localBase s + BitVec.ofNat 64 j) v).away
  intro i hi b hb eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  apply o.localApart (j + b) (by omega)
  rw [← eq]
  exact Discv5.Bucket.X86_64.offset_in valid hi

def scanMemory (s : Cpu) (m : Mem) (seq : Val) :=
  localWrite s (localWrite s (localWrite s (outputWrite s m 72 seq) 8 0) 16 0) 24 0

theorem init_memory (r : ParseRegisters s t) :
    (initPairs t).mem = scanMemory s t.mem t.regs.rax := by
  have sp : t.regs.get .rsp = localBase s := r.stack
  simp (config := {decide := true}) only [initPairs, writeImmediate, setImmediate, storeWord,
    Regs.get_set_ne, sp, r.output, scanMemory, outputWrite, outputBase, localWrite]
  rfl

theorem scan_zero : localRead s (scanMemory s m v) 8 = 0 ∧
    localRead s (scanMemory s m v) 16 = 0 ∧ localRead s (scanMemory s m v) 24 = 0 := by
  unfold scanMemory
  rw [local_same (j := 24) (k := 8) (by decide) (by decide) (by decide),
      local_same (j := 24) (k := 16) (by decide) (by decide) (by decide),
      local_same (j := 16) (k := 8) (by decide) (by decide) (by decide),
      local_self, local_self, local_self]
  exact ⟨rfl, rfl, rfl⟩

theorem scan_keeps (k : Nat) (bound : k = 0 ∨ k = 40) :
    localRead s (scanMemory s m v) k = localRead s (outputWrite s m 72 v) k := by
  unfold scanMemory
  rw [local_same (j := 24) (k := k) (by decide) (by omega) (by omega),
      local_same (j := 16) (k := k) (by decide) (by omega) (by omega),
      local_same (j := 8) (k := k) (by decide) (by omega) (by omega)]

end Discv5.ENRDecode.X86_64
