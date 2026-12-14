import ImportedProofs.Discv5ENRDecode.X86PairStore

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

open Rlp.Reference (Record recordAt)
open Discv5.Bucket.X86_64 (writeN_outside)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {m m' : Mem} {n j : Nat} {value : Val}

theorem putField_only (m : Mem) (ptr disp v : Val) :
    ChangesOnly m (putField m ptr disp v) (ptr + disp) 4 :=
  fun _ away => writeN_outside _ _ _ _ _ away

structure FieldFrame (s : Cpu) (off : Nat) (wire : ByteArray) (m m' : Mem) : Prop where
  frame : KeepsFrame s m m'
  wireBytes : Unchanged m m' (dataBase s off) wire.size
  seq : outputRead s m' 72 = outputRead s m 72

theorem FieldFrame.trans {m'' : Mem} (f : FieldFrame s off wire m m') (g : FieldFrame s off wire m' m'') :
    FieldFrame s off wire m m'' :=
  ⟨⟨f.frame.locals.trans g.frame.locals, f.frame.saved.trans g.frame.saved,
    f.frame.items.trans g.frame.items⟩, f.wireBytes.trans g.wireBytes, g.seq.trans f.seq⟩

theorem field_frame (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (m : Mem) (room : n < 128) (fit : j + 4 ≤ 24) (value : Val) :
    FieldFrame s off wire m (putField m (pairPtr s n) (BitVec.ofNat 64 j) value) := by
  have c := putField_only m (pairPtr s n) (BitVec.ofNat 64 j) value
  have change : ChangesOnly m (putField m (pairPtr s n) (BitVec.ofNat 64 j) value)
      (outputBase s + BitVec.ofNat 64 (pairOffset n + j)) 4 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact c
  have bound : pairOffset n + j + 4 ≤ 3208 := by unfold pairOffset; omega
  obtain ⟨frame, data⟩ := change.output h o bound
  exact ⟨frame, data, change.same_word bound (by decide : 72 + 8 ≤ 3208)
    (by unfold pairOffset; omega)⟩

theorem FieldFrame.scan (f : FieldFrame s off wire t.mem u.mem)
    (r : ScanState s t a off wire rows) (regs : ParseRegisters s u)
    (root : u.regs.get .r14 = t.regs.get .r14) (ptr : u.regs.get .r13 = t.regs.get .r13) :
    ScanState s u a off wire rows :=
  ⟨f.frame.root r.toAtRoot regs root, ptr.trans r.payload, f.wireBytes.payload r.bytes,
    (f.frame.locals.word (by decide : 40 + 8 ≤ 56)).trans r.signature, by rw [f.seq, r.seq]⟩

theorem FieldFrame.previous (f : FieldFrame s off wire m m') {key : Record}
    (prev : PreviousKey s m off wire key) : PreviousKey s m' off wire key :=
  ⟨(f.frame.locals.word (by decide : 8 + 8 ≤ 56)).trans prev.ptr, prev.nonzero,
    (f.frame.locals.word (by decide : 32 + 8 ≤ 56)).trans prev.width, prev.fit⟩

end Discv5.ENRDecode.X86_64
