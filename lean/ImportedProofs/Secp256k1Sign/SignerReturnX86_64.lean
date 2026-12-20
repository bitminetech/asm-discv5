import ImportedProofs.Secp256k1Sign.MacReturnX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Environment Event)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.Secp256k1.Sign.X86_64 (DigestScheduled Interleaved destination)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 30000
set_option maxHeartbeats 4600000

open Crypto.Secp256k1.Sign (operation scalarSite fieldKind)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldImage)
open Crypto.X86_64.Linked (Family)

def OutsideFamily {ι : Type} (f : Family ι) (stop : Val) :=
  ∀ i, ¬ImagePC (f.address i) (byteLength (f.bytes i)) stop

structure SignApart (base stop : Val) : Prop where
  direct : OutsideFamily (Crypto.Secp256k1.Sign.X86_64.family .linux base) stop
  product : OutsideFamily (Crypto.Secp256k1.PointMul.X86_64.family
    (base + destination .linux .multiply)) stop
  inverse : OutsideFamily (Crypto.Secp256k1.PointAffine.X86_64.family
    (base + destination .linux .affine)) stop
  field : ∀ j : Fin 9, ¬ImagePC (base + destination .linux (operation (scalarSite j)))
    (byteLength (fieldImage (fieldKind j))) stop
  mac : MacApart (base + destination .linux .mac) stop

theorem Away.linked {ι : Type} {f : Family ι} {authority : Authority} {outer : BorrowScope}
    {env : Environment outer} {tick : Nat} {s out : Cpu} {events : List Event} {stop : Val}
    (apart : OutsideFamily f stop)
    (ran : Crypto.X86_64.Linked.LinkedSchedule f authority env tick s events out) : Away stop events := by
  intro e seen eq
  obtain ⟨i,hit⟩ := linked_pc ran e seen
  exact apart i (eq ▸ hit)

theorem SignApart.earliest {base stop : Val} {a : Authority} {outer : BorrowScope}
    {env : Environment outer} {tick : Nat} {s out : Cpu} {events : List Event}
    (apart : SignApart base stop)
    (ran : Interleaved false .linux base a env tick s events out) : Away stop events := by
  induction ran with
  | empty => exact fun _ hit => nomatch hit
  | parent run => exact Away.linked apart.direct run
  | product run => exact Away.linked apart.product run
  | inverse run => exact Away.linked apart.inverse run
  | @field j _ _ _ _ run => exact fun e hit eq => apart.field j (eq ▸ field_pc run e hit)
  | digest run => exact apart.mac.digest_run run
  | join _ _ left right => exact left.append right

end Discv5.IDSign.X86_64
