import ImportedProofs.Discv5ENRDecode.X86ListRun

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

open Rlp.Reference (Record)

def valueFields (m : Mem) (dst offset width : Val) :=
  putField (putField m dst 8 offset) dst 12 width

def fieldStores : List Instr :=
  [⟨.mov .d (.mem (baseAddress .r10 8)) (.reg .r8), 4⟩,
    ⟨.mov .d (.mem (baseAddress .r10 12)) (.reg .r9), 4⟩]

def storeValue (t : Cpu) := storeField (storeField t .r8 8 4) .r9 12 4

def adjustList (t : Cpu) := addReg (subReg t .r8 .rax) .r9 .rax 3
def storeList (t : Cpu) := jumpTo (storeValue (adjustList t)) 344 5

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {n : Nat}

theorem write_value (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (live : t.ms = none) (room : n < 128) (dest : t.regs.get .r10 = pairPtr s n) :
    Run a t fieldStores (storeValue t) ∧ FieldFrame s off wire t.mem (storeValue t).mem ∧
    (storeValue t).mem = valueFields t.mem (pairPtr s n) (t.regs.get .r8) (t.regs.get .r9) := by
  have first := run_store_field a t .r8 8 4 live (o.field room dest (j := 8) (by decide))
  have second := run_store_field a _ .r9 12 4 first.live (o.field room dest (j := 12) (by decide))
  have mem : (storeValue t).mem = valueFields t.mem (pairPtr s n) (t.regs.get .r8) (t.regs.get .r9) := by
    rw [← dest]; rfl
  refine ⟨first.append second, ?_, mem⟩
  rw [mem]
  exact (field_frame h o _ room (j := 8) (by decide) _).trans
    (field_frame h o _ room (j := 12) (by decide) _)

theorem run_store_list (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (live : t.ms = none) (pc : t.rip = base + 523#64)
    (room : n < 128) (dest : t.regs.get .r10 = pairPtr s n) :
    Run a t Block.at523.ops (storeList t) ∧ FieldFrame s off wire t.mem (storeList t).mem ∧
    (storeList t).mem = valueFields t.mem (pairPtr s n) (t.regs.get .r8 - t.regs.get .rax)
      (t.regs.get .r9 + t.regs.get .rax) ∧ (storeList t).rip = base + 886#64 := by
  have first := run_sub a t .r8 .rax live
  have second := run_add a _ .r9 .rax 3 first.live
  obtain ⟨write, frame, mem⟩ := write_value (t := adjustList t) h o second.live room dest
  have endPC : (storeList t).rip = base + 886#64 := by
    simp only [storeList, jumpTo, storeValue, adjustList, addReg, subReg, storeField, pc, BitVec.add_assoc]
    rfl
  have jump := run_jump a _ 344 5 write.live (by
    change canonical (storeList t).rip = true
    rw [endPC]; exact (h.code.code 886 (by rw [size_eq]; decide)).1)
  exact ⟨((first.append second).append write).append jump, frame, mem, endPC⟩

end Discv5.ENRDecode.X86_64
