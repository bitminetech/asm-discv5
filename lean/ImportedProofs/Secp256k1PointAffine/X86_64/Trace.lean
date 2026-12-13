import ImportedProofs.Secp256k1PointAffine.X86_64.ProductPublic

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def trace {s : Cpu} {a : Authority} (h : WrapperEntry s a) (permissions : ScopedAuthority (scope s) a) :
    List Event :=
  let sequence := h.products permissions
  sequence.final.trace ++ publicEvents leave (afterYDecode (afterPower h permissions))

theorem trace_parts {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) :
    trace h permissions =
      (((((h.power_run permissions).trace ++ ProductSite.xProduct.trace (afterPower h permissions)) ++
        ProductSite.xDecode.trace (afterXProduct (afterPower h permissions))) ++
        ProductSite.yProduct.trace (afterXDecode (afterPower h permissions))) ++
        ProductSite.yDecode.trace (afterYProduct (afterPower h permissions))) ++
        publicEvents leave (afterYDecode (afterPower h permissions)) := rfl

attribute [local irreducible] afterPower ProductSite.out

theorem trace_public {s t : Cpu} {a b : Authority} (hs : WrapperEntry s a) (ht : WrapperEntry t b)
    (ps : ScopedAuthority (scope s) a) (pt : ScopedAuthority (scope t) b) (same : PublicInputs s t) :
    trace hs ps = trace ht pt := by
  let stagesS := hs.products ps
  let stagesT := ht.products pt
  let startS : ProductCommon s (afterPower hs ps) := (hs.power_run ps).common
  let startT : ProductCommon t (afterPower ht pt) := (ht.power_run pt).common
  have xp := ProductSite.xProduct.public_trace hs ht same startS startT
    (hs.power_return_pc ps) (ht.power_return_pc pt)
  let xS : ProductCommon s (afterXProduct (afterPower hs ps)) := stagesS.xProduct.common startS hs
  let xT : ProductCommon t (afterXProduct (afterPower ht pt)) := stagesT.xProduct.common startT ht
  have xd := ProductSite.xDecode.public_trace hs ht same xS xT
    stagesS.xProduct.serial.pc stagesT.xProduct.serial.pc
  let xdS : ProductCommon s (afterXDecode (afterPower hs ps)) := stagesS.xDecode.common xS hs
  let xdT : ProductCommon t (afterXDecode (afterPower ht pt)) := stagesT.xDecode.common xT ht
  have yp := ProductSite.yProduct.public_trace hs ht same xdS xdT
    stagesS.xDecode.serial.pc stagesT.xDecode.serial.pc
  let yS : ProductCommon s (afterYProduct (afterPower hs ps)) := stagesS.yProduct.common xdS hs
  let yT : ProductCommon t (afterYProduct (afterPower ht pt)) := stagesT.yProduct.common xdT ht
  have yd := ProductSite.yDecode.public_trace hs ht same yS yT
    stagesS.yProduct.serial.pc stagesT.yProduct.serial.pc
  let yds := stagesS.final.common.ctx
  let ydt := stagesT.final.common.ctx
  have sameExit : (afterYDecode (afterPower hs ps)).rip = (afterYDecode (afterPower ht pt)).rip :=
    stagesS.yDecode.serial.pc.trans ((congrArg (ProductSite.yDecode.continueAt) same.pc).trans stagesT.yDecode.serial.pc.symm)
  have last := leave_public sameExit (yds.stack_public same ydt) yds.live ydt.live
  rw [trace_parts, trace_parts, power_public hs ht ps pt same, xp, xd, yp, yd, last]

end Discv5.Imported.Secp256k1PointAffine.X86_64
