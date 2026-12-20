import ImportedProofs.Secp256k1Sign.RecordChangeCache
import ImportedProofs.Discv5ReseedRISCV64.LinuxMemory
import Proofs.Discv5SetEndpointRISCV64Endpoint
import Equal.Discv5EmitRecordRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Reseed.RISCV64 (readView readView_bytes)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Cached action_fits)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {s t : Machine} {bs : ByteArray} {record : EthLib.Networking.Enr.Enr}
    {actual : Nat} {trace : Transcript} {p : Placement} {base : Address} {m : Arm64.Memory}

private theorem input_byte {a : Address} {n j : Nat} (h : j < n) :
    (Copy.RISCV64.inputBytes (copyPlacement p) s n a)[j]? =
      some ((view p s).byteAt (a + BitVec.ofNat 64 j)) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [Copy.RISCV64.inputBytes]; rfl
    | succ j =>
      rw [Copy.RISCV64.inputBytes, List.getElem?_cons_succ, ih (by omega)]
      simp only [BitVec.add_assoc, BitVec.ofNat_add]
      rw [BitVec.add_comm (1#64)]

def MappedCache (p : Placement) (s : Machine) (m : Arm64.Memory) : Prop :=
  ∀ i < 2096, (view p s).byteAt (stateAddress p s + BitVec.ofNat 64 i) =
    stateAt m (stateAddress p s) i

theorem cache (mapped : MappedCache p s m)
    (bytes : Cached (stateAt m (stateAddress p s)) bs)
    (encoded : record.encode = .ok bs) : Encodes p s record := by
  have word := SetEndpoint.RISCV64.mappedBytes_congr_at
    (m := view p s) (n := readView m (fun _ => True) (fun _ => True))
    (lengthField p s) 8 (fun i hi => by
      simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using mapped (184 + i) (by omega))
  rw [readView_bytes,SailPort.readValue_eight] at word
  have len : cachedLength p s = bs.size :=
    congrArg BitVec.toNat (word.trans bytes.word) |>.trans bytes.size
  refine ⟨bs,encoded,?_⟩
  rw [cachedBytes,len]
  apply List.ext_getElem
  · rw [Copy.RISCV64.inputBytes_length,List.length_map,Array.length_toList]
    rfl
  intro i hi hj
  rw [Copy.RISCV64.inputBytes_length] at hi
  have item := input_byte (p := p) (s := s) (a := (input p s).base) hi
  rw [List.getElem?_eq_getElem (by rw [Copy.RISCV64.inputBytes_length]; exact hi)] at item
  have addr : (view p s).byteAt ((input p s).base + BitVec.ofNat 64 i) =
      m.read8 (stateAddress p s + 192 + BitVec.ofNat 64 i) := by
    simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using mapped (192 + i) (by have := bytes.small; omega)
  rw [Option.some.inj item,addr,bytes.byte i hi,getElem!_pos bs i hi,List.getElem_map,Array.getElem_toList]
  rfl

theorem emit_completed (entry : Entry p actual s base) (run : Completed base s t trace)
    (mapped : MappedCache p s m) (bytes : Cached (stateAt m (stateAddress p s)) bs)
    (encoded : record.encode = .ok bs)
    (space : 328 ≤ Action.RISCV64.capacity p s - 24 - Action.RISCV64.used p s) :
    ResultFor p s t (some ((action (Action.RISCV64.used p s) bs).reservation,
      bs.data.toList.map UInt8.toBitVec)) := by
  have done := (_root_.RISCV64.discv5_emit_record.equal.reference p actual s base t trace
    entry run).2 record (cache mapped bytes encoded)
  rw [action_fits space bytes.small encoded] at done
  exact done

end Discv5.RecordChange.RISCV64
