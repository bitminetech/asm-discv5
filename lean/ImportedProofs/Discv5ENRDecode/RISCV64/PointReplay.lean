import ImportedProofs.Secp256k1Sign.LinuxRun
import ImportedProofs.Discv5ENRDecode.RISCV64.Live
import ImportedProofs.Discv5ENRDecode.RISCV64.ExpandSerial
import ImportedProofs.Secp256k1Sign.LinuxConsumers
import Proofs.Secp256k1Decompress.RISCVPlatform

namespace Discv5.ENRDecode.RISCV64.Point

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Reseed.RISCV64
  (TranslatedMemory PeerWrite VirtualState SamePermission PeerPlatform NativeEffects applyPeer
    applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects frame_widen)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch)
open Expand
  (images fetchRegion scope image_fits image_address)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem idle {I : Type} {family : Images I} {s t : CPU} {events}
    (path : Replay family s events t) (area : Addr → Prop) (tick : Nat) :
    Crypto.RISCV64.Linked.Scheduled family (⟨fun _ cpu => cpu.mem, fun _ _ _ _ => rfl⟩ :
      MemorySchedule area) tick s events t := by
  induction path generalizing tick with
  | nil => exact .nil _ _
  | @step _ _ r op _ fetched allowed _ ih =>
    exact Crypto.RISCV64.Linked.Scheduled.step (r := r) (op := op) fetched allowed (ih _)

theorem effectful_replay {base : Addr} {s serial initial : CPU}
    {groups : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (run : Replay (images base) s groups serial) (code : Loaded (images base) s.mem)
    (within : ∀ r i, i < byteLength ((images base).bytes r) →
      layout.observed ((images base).address r + BitVec.ofNat 64 i))
    (alignment : base.toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (here : Live layout ordinary entered initial m s)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = groups.length) :
    ∃ final instructions, UserPeerTrace layout ordinary m peers groups instructions final ∧
      Live layout ordinary entered initial final serial ∧ NativeEffects m final := by
  have even (r) : ((images base).address r).toNat % 2 = 0 := by
    have h := (image_fits base r).2
    rw [image_address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨final,asts,trace,effects,projected,stable,frame,permissions⟩ :=
    (Discv5.IDSign.RISCV64.Linux.decompress base).run (idle run layout.observed 0) code (fun _ _ _ => rfl)
      within even executable (fun _ h => h) platform here.view here.system here.perms here.frame peers ticks
  exact ⟨final,asts,trace,⟨projected,here.system.trans stable,here.frame.trans frame,
    here.effects.trans effects,permissions,here.fixed.trans (Crypto.Secp256k1.Decompress.RISCV64.keeps_platform run code)⟩,effects⟩

end Discv5.ENRDecode.RISCV64.Point
