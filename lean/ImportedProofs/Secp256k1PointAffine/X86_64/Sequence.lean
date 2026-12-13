import ImportedProofs.Secp256k1PointAffine.X86_64.ProductCommon

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def prefixTrace (s : Cpu) : List Event :=
  publicEvents entry s ++ [((entryState s).rip, powerCall, [⟨true, s.regs.get .rsp - 128#64, 8⟩])]

def afterPower {s : Cpu} {a : Authority} (h : WrapperEntry s a) (permissions : ScopedAuthority (scope s) a) : Cpu :=
  (h.power_admission permissions).invocation.returned

structure SequenceState (s t : Cpu) (a : Authority) where
  common : ProductCommon s t
  trace : List Event
  replay : LinkedReplay (familyAt s.rip) a s trace t

def WrapperEntry.power_run {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) : SequenceState s (afterPower h permissions) a where
  common := h.power_common permissions
  trace := prefixTrace s ++ (h.power_admission permissions).invocation.trace
  replay := (enter_power_replay h.live h.wrapper h.wrapperCode h.entry_data h.power_slot).append
    (power_replay (h.power_admission permissions))

theorem WrapperEntry.power_return_pc {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) : (afterPower h permissions).rip = s.rip + 0x55#64 :=
  (power_return_effect (h.power_admission permissions) (power_entry_effect s h.live h.power_target)).pc

theorem SequenceState.product {s t : Cpu} {a : Authority} (stage : SequenceState s t a)
    (h : WrapperEntry s a) (site : ProductSite) (pc : t.rip = s.rip + BitVec.ofNat 64 site.startOffset) :
    ProductRun s t a site := by
  have sameBase : ((familyAt s.rip).address .multiply) = mulBase s.rip := by
    change powBase s.rip + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset = mulBase s.rip
    unfold powBase mulBase
    rw [BitVec.add_assoc]
    rfl
  have wrap := stage.replay.keeps_code h.wrapperCode h.wrapper
  have mul := stage.replay.keeps_code h.multiplierCode h.multiplier
  rw [sameBase] at mul
  exact h.run_product site stage.common.ctx pc wrap mul (stage.common.field h) (stage.common.n0 h) (stage.common.right_reduced site)

def SequenceState.advance {s t : Cpu} {a : Authority} (stage : SequenceState s t a)
    (h : WrapperEntry s a) (site : ProductSite) (run : ProductRun s t a site) :
    SequenceState s (site.out t) a where
  common := run.common stage.common h
  trace := stage.trace ++ site.trace t
  replay := stage.replay.append run.replay

def afterXProduct (t : Cpu) : Cpu := ProductSite.xProduct.out t
def afterXDecode (t : Cpu) : Cpu := ProductSite.xDecode.out (afterXProduct t)
def afterYProduct (t : Cpu) : Cpu := ProductSite.yProduct.out (afterXDecode t)
def afterYDecode (t : Cpu) : Cpu := ProductSite.yDecode.out (afterYProduct t)

structure ProductSequence {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) (t : Cpu) where
  start : t = afterPower h permissions
  xProduct : ProductRun s t a .xProduct
  xDecode : ProductRun s (afterXProduct t) a .xDecode
  yProduct : ProductRun s (afterXDecode t) a .yProduct
  yDecode : ProductRun s (afterYProduct t) a .yDecode
  final : SequenceState s (afterYDecode t) a

def WrapperEntry.products {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) : ProductSequence h permissions (afterPower h permissions) := by
  let first := h.power_run permissions
  have xp := first.product h .xProduct (h.power_return_pc permissions)
  let second := first.advance h .xProduct xp
  have xd := second.product h .xDecode xp.serial.pc
  let third := second.advance h .xDecode xd
  have yp := third.product h .yProduct xd.serial.pc
  let fourth := third.advance h .yProduct yp
  have yd := fourth.product h .yDecode yp.serial.pc
  exact ⟨rfl, xp, xd, yp, yd, fourth.advance h .yDecode yd⟩

end Discv5.Imported.Secp256k1PointAffine.X86_64
