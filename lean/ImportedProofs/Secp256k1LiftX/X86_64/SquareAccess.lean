import ImportedProofs.Secp256k1LiftX.X86_64.Invocation
import Proofs.Poly1305.X86BlocksAccess
import ImportedProofs.Secp256k1PointAffine.X86_64.WrapperEntry

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents dataEvents_append data_grants_of_events localAccesses)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice)
open Crypto.P256.PointLoad.X86_64
  (scanWord xorCoordinate join errorStatus assign assignLogic loadState xorState joinState
    load_step xor_step join_step error_step)

private theorem load_access (s : Cpu) (r : GPR) (off : Val) :
    localAccesses s (scanWord r off) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [scanWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

private theorem xor_access (s : Cpu) (r : GPR) (off : Val) (len : Nat) :
    localAccesses s (xorCoordinate r off len) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [xorCoordinate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem observe_square (s : Cpu) (live : s.ms = none) :
    dataEvents squareCode s = some
      ([(96 : Val), 104, 112, 120, 32, 40, 48, 56].map (fun off => ⟨false, s.regs.get .rsp + off, 8⟩)) := by
  have pure (t : Cpu) (d r : GPR) : localAccesses t (join d r) = some [] := rfl
  have statusAccess (t : Cpu) : localAccesses t errorStatus = some [] := rfl
  have branchAccess (t : Cpu) : localAccesses t rejectSquare = some [] := rfl
  simp (config := {decide := true}) [squareCode, compareSquare, dataEvents, load_access, xor_access, pure,
    statusAccess, branchAccess, load_step, xor_step, join_step, loadState, xorState, joinState, assign,
    assignLogic, Regs.get_set_ne, live]

theorem Invocation.square_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a squareCode t := by
  apply data_grants_of_events (observe_square t ctx.live)
  intro event present
  obtain ⟨offset, selected, rfl⟩ := List.mem_map.mp present
  let locals := regionSlice (stackReserve s) 184 200
  have stack := Readable.slice h.stackRead 184 200 (by change 384 ≤ 432; decide)
  have base : locals.base = t.regs.get .rsp := by
    change (regionSlice (stackReserve s) 184 200).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack]
  have allowed (off : Nat) (fit : off + 8 ≤ 200) :
      DataPermitted a ⟨false, t.regs.get .rsp + BitVec.ofNat 64 off, 8⟩ := by
    rw [← base]
    exact checked_access (r := locals) false stack.extent stack.read off 8 fit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact allowed 96 (by decide)
  · exact allowed 104 (by decide)
  · exact allowed 112 (by decide)
  · exact allowed 120 (by decide)
  · exact allowed 32 (by decide)
  · exact allowed 40 (by decide)
  · exact allowed 48 (by decide)
  · exact allowed 56 (by decide)

end Discv5.Imported.Secp256k1LiftX.X86_64
