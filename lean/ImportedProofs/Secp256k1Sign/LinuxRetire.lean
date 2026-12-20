import ImportedProofs.Discv5ReseedRISCV64.WholeEffects
import ImportedProofs.Secp256k1Sign.LinuxSigner
import ImportedProofs.Secp256k1Sign.LoanRISCV64

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.Secp256k1.Sign.RISCV64 (program)
open Crypto.Secp256k1.SignImage.RISCV64 (instructions)
open Crypto.Baseline (BorrowScope)
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)


set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem retire_signer {base : Addr} {scope : BorrowScope} {c : Nested base}
    {s out initial : CPU} {events : List (List Access)}
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine} {tick : Nat} {schedule : MemorySchedule scope.protected}
    (loan : Loan c scope)
    (run : Crypto.RISCV64.Linked.Scheduled (program base) schedule tick s events out)
    (code : Loaded (program base) s.mem)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (aligned : base.toNat % 2 = 0)
    (executable : initial.mem.canExec base (byteLength instructions + 2) = true)
    (seen : ∀ a, layout.observed a → scope.protected a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, UserPeerTrace layout ordinary m peers events asts final ∧ NativeEffects m final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission initial out := by
  exact (signer base).run run code scheduleRights loan.text.parent (fun _ => aligned)
    (fun _ => executable) seen platform view system rights metadata peers ticks

end Discv5.IDSign.RISCV64.Linux
