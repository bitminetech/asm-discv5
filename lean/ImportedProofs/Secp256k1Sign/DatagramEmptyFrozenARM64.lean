import ImportedProofs.Secp256k1Sign.DatagramEmptyRegionsARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

variable {u : State}
  (a : Landing decoder .linuxNode cpu.pc (cpu.sp-96) buffers input (toDecoder .linuxNode u))

def quiet (s : Crypto.Baseline.BorrowScope) : BorrowEnvironment s (fun _ => True) where
  advance _ c := c
  event _ _ := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

def schedule := quiet a.entry.call.scope

open Discv5.PacketDecode.ARM64 (stackBuffer headerBuffer)

theorem proceed : Continuation a (schedule a) 0 := by
  refine ⟨⟨by unfold Region.Valid;decide +kernel,?_⟩,fun _ _ _ _ => rfl,?_⟩
  · exact separate (by rw [stackBuffer,a.entry.stack];decide +kernel)
  · intro es v run success
    exact ((drop_status input).mpr empty (run.returned.2.2.2.1.symm.trans success)).elim

theorem frozen {q : Address} (hi : 0xe0000 ≤ q.toNat) : Frozen a (schedule a) q := by
  refine ⟨?_,fun _ _ => rfl⟩
  change ¬ ((headerBuffer (toDecoder .linuxNode u)).Contains q ∨
    (stackBuffer (toDecoder .linuxNode u)).Contains q)
  rw [headerBuffer,stackBuffer,a.entry.header,a.entry.stack]
  change ¬ ((0x60088 ≤ q.toNat ∧ q.toNat < 0x60088+1064) ∨
    (0xdf600 ≤ q.toNat ∧ q.toNat < 0xdf600+2560))
  omega

theorem leave {es v} (h : Decoded a.entry (schedule a) 0 es v)
    (m : Mounted (toDecoder .linuxNode u)) (i : Fin 12) :
    v.mem.canRead (cpu.sp-96 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  refine Eq.trans ?_ (m.resident.read (cpu.sp-96 + BitVec.ofNat 64 (8 * i.val)) 8)
  apply canRead_cells_eq
  intro j hj
  have hi : 0xe0000 ≤ (cpu.sp-96+BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j).toNat := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    change 0xe0000 ≤ (BitVec.ofNat 64 0xe0000 + BitVec.ofNat 64 (8 * i.val+j)).toNat
    rw [index (by omega)]
    omega
  exact decoder_frame h.ran h.safe _ (frozen a hi).1 (frozen a hi).2

end Discv5.OnDatagram.ARM64.Example
