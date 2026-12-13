import ImportedProofs.Secp256k1LiftX.X86_64.SquareAccess
import ImportedProofs.Secp256k1LiftX.X86_64.Parity

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents data_grants_of_events localAccesses)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)

private theorem literal_access (s : Cpu) (offset : Nat) (word : Val) :
    localAccesses s (literal offset word) =
      some [⟨true, s.regs.get .rsp + BitVec.ofNat 64 offset, 8⟩] := by
  simp [literal, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

theorem literal_events (t : Cpu) (live : t.ms = none) (offset : Nat) (value : Val) :
    dataEvents [literal offset value, literal (offset + 8) 0, literal (offset + 16) 0,
      literal (offset + 24) 0] t =
      some ([offset, offset + 8, offset + 16, offset + 24].map
        (fun off => ⟨true, t.regs.get .rsp + BitVec.ofNat 64 off, 8⟩)) := by
  simp only [dataEvents, literal_access, literal_effect, live, List.map_cons,
    List.map_nil, Option.bind_some, List.singleton_append, Option.map_some]

set_option maxHeartbeats 2500000 in
theorem Invocation.literal_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) (offset : Nat) (value : Val) (fit : offset + 32 ≤ 200) :
    DataGrants a [literal offset value, literal (offset + 8) 0, literal (offset + 16) 0,
      literal (offset + 24) 0] t := by
  apply data_grants_of_events (literal_events t ctx.live offset value)
  intro event present
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp present
  let locals := regionSlice (stackReserve s) 184 200
  have writable := Writable.slice h.stackWrite 184 200 (by change 384 ≤ 432; decide)
  have base : locals.base = t.regs.get .rsp := by
    change (regionSlice (stackReserve s) 184 200).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack]
  rw [← base]
  apply checked_access (r := locals) true writable.extent writable.write off 8
  change off + 8 ≤ 200
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> omega

theorem Invocation.parity_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a parityCode t := by
  apply parity_grants
  let locals := regionSlice (stackReserve s) 184 200
  have readable := Readable.slice h.stackRead 184 200 (by change 384 ≤ 432; decide)
  have base : locals.base = t.regs.get .rsp := by
    change (regionSlice (stackReserve s) 184 200).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack]
  rw [← base]
  exact checked_access (r := locals) false readable.extent readable.read 96 8 (by change 104 ≤ 200; decide)

end Discv5.Imported.Secp256k1LiftX.X86_64
