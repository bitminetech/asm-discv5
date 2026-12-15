import ImportedProofs.Discv5ENRDecode.RISCV64.HashWindow

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace HashCall

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Discv5.Hash.RISCV64
  (NativeEntry HashSchedule HashNativeRun HashReturn wrapperStack wrapperFrame hashReference hashMessage
    wrappedAddress hashObservations digestArgsBlock restoreBlock prefixBlock)
open Discv5.IDVerify.RISCV64
  (hashLayout hashPeer hashCallView hashCallMemory hashSetupSteps peerWindow peerWindow_length)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Rlp.Reference.Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {kind : Discv5.Hash.RISCV64.LinkedImage} {place : Placement}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}

open Discv5.IDVerify.RISCV64 (hashCallView_reference)
open Crypto.ARM64.Imported (memoryBytes32 perm_write8 canRead_write8)

/-- Keep the caller's permission map and lift the returned bytes from the
    child's restricted view. Unchanged octets retain their original cells. -/
def projectMemory (old new : Memory) : Memory :=
  ⟨fun a => if new.read8 a = old.read8 a then old.cells a else (old.write8 a (new.read8 a)).cells a⟩

def project (u v : CPU) : CPU := {v with mem := projectMemory u.mem v.mem}

theorem project_byte (u v : CPU) (p : Addr) :
    (project u v).mem.read8 p = v.mem.read8 p := by
  by_cases eq : v.mem.read8 p = u.mem.read8 p
  · have cells : (project u v).mem.cells p = u.mem.cells p := if_pos eq
    exact (read8_of_cell _ cells).trans eq.symm
  · have cells : (project u v).mem.cells p = (u.mem.write8 p (v.mem.read8 p)).cells p := if_neg eq
    rw [read8_of_cell _ cells]; simp

theorem project_perm (u v : CPU) : SamePermission u (project u v) := by
  intro p
  by_cases eq : v.mem.read8 p = u.mem.read8 p
  · have cells : (project u v).mem.cells p = u.mem.cells p := if_pos eq
    unfold Arm64.Memory.perm
    rw [cells]
  · have cells : (project u v).mem.cells p = (u.mem.write8 p (v.mem.read8 p)).cells p := if_neg eq
    apply Eq.trans (perm_write8 _ p p (v.mem.read8 p)).symm
    unfold Arm64.Memory.perm
    rw [cells]

theorem project_reads (u v : CPU) : KeepsReads u (project u v) := by
  intro p h
  by_cases eq : v.mem.read8 p = u.mem.read8 p
  · have cells : (project u v).mem.cells p = u.mem.cells p := if_pos eq
    rw [(cells_permit _ _ cells).1]; exact h
  · have cells : (project u v).mem.cells p = (u.mem.write8 p (v.mem.read8 p)).cells p := if_neg eq
    rw [(cells_permit _ _ cells).1]; exact canRead_write8 _ _ _ _ _ h

theorem project_view (h : VirtualState (hashLayout layout u) out v) : VirtualState layout out (project u v) :=
  ⟨⟨h.regs.pc, h.regs.gprs⟩, fun a hit => (h.ram a hit).trans (project_byte u v a).symm⟩

theorem project_result
    (h : HashReturn (hashCallView layout u u) v (hashReference (hashCallView layout u u))) :
    HashReturn u (project u v) (hashReference u) := by
  rw [hashCallView_reference] at h
  refine ⟨h.returns, h.sp, h.saved, h.status, ?_⟩
  have bytes : (project u v).mem.read8 = v.mem.read8 := funext (project_byte u v)
  simpa only [memoryBytes32, bytes] using h.digest

theorem digest_bytes (h : HashReturn u v (hashReference u)) (mode : u.reg 13 ≠ 0) :
    octets v.mem (u.reg 12) 32 = (EthLib.Cryptography.Hash.Keccak.keccak256 (hashMessage u).bytes).toList := by
  have read := h.digest
  rw [hashReference, if_neg mode, Crypto.Reference.keccak256] at read
  apply List.ext_getElem
  · simp [octets, EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256]
  · intro i _ within
    have fit : i < 32 := by simpa using within
    have byte := congrArg (fun w : Vector (BitVec 8) 32 => w[i]) read
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at byte
    simp [octets]
    exact (congrArg UInt8.ofBitVec byte).trans (UInt8.ofBitVec_toBitVec _)

end HashCall

end Discv5.ENRDecode.RISCV64
