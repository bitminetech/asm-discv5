import ImportedProofs.Secp256k1PublicKey.RISCV64.PeerChildren
import ImportedProofs.Secp256k1PublicKey.RISCV64.Children
import ImportedProofs.Secp256k1PublicKey.RISCV64.PrepareCode
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserPublish

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Secp256k1PointAffine.RISCV64 (UserPeerTrace)

def throughMultiply : List Op :=
  dispatchOps ++ prepareOps.map Op.core ++ mulArguments.map Op.core ++ [mulJump]

def throughAffine : List Op := affineArguments.map Op.core ++ [affineJump]

theorem throughAffine_state (s : CPU) : executeWrapper throughAffine s = enterAffine s := by
  simp only [throughAffine, enterAffine, affineSite, executeWrapper, List.foldl_append, List.foldl_map]
  rfl

private theorem appendPath {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {first mid last : RegisterMachine} {a b : List (Option (PeerWrite layout ordinary))}
    {x y : List instruction} (p : PeerLocalPath layout ordinary first a x mid)
    (q : PeerLocalPath layout ordinary mid b y last) :
    PeerLocalPath layout ordinary first (a ++ b) (x ++ y) last := by
  induction p with
  | nil => exact q
  | cons ran frame _ ih => exact .cons ran frame (ih q)

abbrev mulFamily (base : Addr) := Secp256k1PointMul.RISCV64.familyAt (mulBase base)
abbrev affineFamily (base : Addr) := Secp256k1PointAffine.RISCV64.familyAt (affineBase base)

structure SuccessPlatform (base : Addr) (s : CPU) : Prop where
  mulAligned : ∀ i, ((mulFamily base).address i).toNat % 2 = 0
  mulExec : ∀ i, s.mem.canExec (Secp256k1PointMul.RISCV64.fetchRegion (mulBase base) i).base
    (Secp256k1PointMul.RISCV64.fetchRegion (mulBase base) i).bytes = true
  affineAligned : (affineBase base).toNat % 2 = 0
  affineExec : ∀ i, s.mem.canExec (Secp256k1PointAffine.RISCV64.codeRegion (affineBase base) i).base
    (Secp256k1PointAffine.RISCV64.codeRegion (affineBase base) i).bytes = true

structure SuccessReplay (base : Addr) (s mulOut affineOut : CPU) (mulEvents affineEvents : List (List Access))
    (d : Nat) : Prop where
  beforeMultiply : WrapperCertified base s throughMultiply
  mulCode : Loaded (mulFamily base) (executeWrapper throughMultiply s).mem
  mul : Replay (mulFamily base) (executeWrapper throughMultiply s) mulEvents mulOut
  arguments : WrapperCertified base mulOut throughAffine
  affineCode : Loaded (affineFamily base) (executeWrapper throughAffine mulOut).mem
  affine : Replay (affineFamily base) (executeWrapper throughAffine mulOut) affineEvents affineOut
  afterAffine : WrapperCertified base affineOut successExitOps
  result : ReturnedSuccess s (executeWrapper successExitOps affineOut) d

set_option maxRecDepth 12000 in
theorem successful_peer_execution {base : Addr} {s mulOut affineOut : CPU}
    {mulEvents affineEvents : List (List Access)} {d : Nat}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (platform : PeerPlatform layout ordinary m s) (native : SuccessPlatform base s)
    (view : VirtualState layout m s) (serial : SuccessReplay base s mulOut affineOut mulEvents affineEvents d)
    (p0 p1 p2 p3 p4 : List (Option (PeerWrite layout ordinary)))
    (l0 : p0.length = throughMultiply.length) (l1 : p1.length = mulEvents.length)
    (l2 : p2.length = throughAffine.length) (l3 : p3.length = affineEvents.length)
    (l4 : p4.length = successExitOps.length) :
    ∃ m0 m1 m2 m3 m4 astMul astAffine asts,
      WrapperPeerExecution layout ordinary m p0 (wrapperTrace throughMultiply s) m0 ∧
      UserPeerTrace layout ordinary m0 p1 mulEvents astMul m1 ∧
      WrapperPeerExecution layout ordinary m1 p2 (wrapperTrace throughAffine mulOut) m2 ∧
      UserPeerTrace layout ordinary m2 p3 affineEvents astAffine m3 ∧
      WrapperPeerExecution layout ordinary m3 p4 (wrapperTrace successExitOps affineOut) m4 ∧
      PeerLocalPath layout ordinary m (p0 ++ p1 ++ p2 ++ p3 ++ p4) asts m4 ∧
      VirtualState layout m4 (executeWrapper successExitOps affineOut) ∧
      ReturnedSuccess s (executeWrapper successExitOps affineOut) d ∧
      SystemRegistersAgree m m4 ∧ RAMFrame ordinary m m4 := by
  obtain ⟨m0, ran0, v0, sys0, frame0, rights0⟩ := wrapper_peer_execution platform view serial.beforeMultiply
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) p0 l0
  obtain ⟨m1, astMul, ran1, v1, sys1, frame1, rights1⟩ := multiply_peers serial.mul serial.mulCode
    native.mulAligned native.mulExec platform v0 sys0 rights0 frame0 p1 l1
  have sys01 := sys0.trans sys1
  have frame01 := frame0.trans frame1
  obtain ⟨m2, ran2, v2, sys2, frame2, rights2⟩ := wrapper_peer_execution platform v1 serial.arguments
    sys01 rights1 frame01 p2 l2
  have sys02 := sys01.trans sys2
  have frame02 := frame01.trans frame2
  obtain ⟨m3, astAffine, ran3, v3, sys3, frame3, rights3⟩ := affine_peers serial.affine serial.affineCode
    native.affineAligned native.affineExec platform v2 sys02 rights2 frame02 p3 l3
  have sys03 := sys02.trans sys3
  have frame03 := frame02.trans frame3
  obtain ⟨m4, ran4, v4, sys4, frame4, _⟩ := wrapper_peer_execution platform v3 serial.afterAffine
    sys03 rights3 frame03 p4 l4
  obtain ⟨ast0, path0⟩ := wrapper_path ran0
  obtain ⟨ast2, path2⟩ := wrapper_path ran2
  obtain ⟨ast4, path4⟩ := wrapper_path ran4
  have path := appendPath (appendPath (appendPath (appendPath path0 ran1.path) path2) ran3.path) path4
  exact ⟨m0,m1,m2,m3,m4,astMul,astAffine,_,ran0,ran1,ran2,ran3,ran4,path,v4,serial.result,
    sys03.trans sys4,frame03.trans frame4⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64
