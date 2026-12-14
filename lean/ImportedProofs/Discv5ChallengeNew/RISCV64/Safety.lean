import ImportedProofs.Discv5ChallengeNew.RISCV64.CalleeSafety

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}


variable {plan' : Timeline layout ordinary} {initial' out' : RegisterMachine}
  {final final' : CPU} {code' : List instruction}

open Discv5.Random.RISCV64 (nativeByte)

structure DrawSafe (layout : TranslatedMemory) (ordinary : Addr → Prop) (copy : CopyMap)
    (linked : LinkedImage) (s child : CPU) (m out : RegisterMachine) (events : Events) : Prop where
  granted : RandomGrant layout ordinary copy linked child m
  nested : ∃ history, Discv5.Random.RISCV64.WrapperRun
    (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked child))
    ordinary copy linked child m history events out
  covered : ∀ a, randomWrites linked child a → InLoans (writeLoans s) a
  frame : ∀ a, layout.observed a → ¬randomWrites linked child a →
    nativeByte layout out a = nativeByte layout m a

theorem DrawRun.safe {draw : Draw} {events : Events}
    (entry : Entry layout ordinary p linked s initial)
    (r : DrawRun plan start copy linked s initial m current draw out code events t) :
    DrawSafe layout ordinary copy linked s (drawChild linked s current) m out events := by
  have kept := (_root_.RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _
    r.grant.boundary r.call).2
  refine ⟨r.grant, ⟨_, r.call.native⟩, ?_, ?_⟩
  · refine random_writes_covered (linked := linked) (initial := s)
      (current := drawChild linked s current) entry.stackDepth r.args.sp r.args.state ?_
    exact random_chunk_is_slot (linked := linked) (initial := s)
      (current := drawChild linked s current) (offset := draw.offset) entry.slotFits
      (Nat.le_trans draw.fit (by decide)) r.args.dst r.args.width
  · intro a seen outside
    exact kept a seen (fun h => outside (.inl h)) (fun h => outside (.inr (.inl h)))
      (fun h => outside (.inr (.inr h)))

structure Safe (r : Recording plan p copy store linked s initial out code t) : Prop where
  wrapper : WrapperSafe linked s r.observation
  sender : CopySafe copy linked s .sender r.observation.sender
  endpoint : CopySafe copy linked s .endpoint r.observation.endpoint
  iv : DrawSafe layout ordinary copy linked s (drawChild linked s (clockNext linked r.stamp))
    r.ivChild r.a r.observation.iv
  protocol : CopySafe copy linked s .protocol r.observation.protocol
  nonce : CopySafe copy linked s .nonce r.observation.nonce
  idNonce : DrawSafe layout ordinary copy linked s (drawChild linked s (idNonceNext linked r.v))
    r.idChild r.c r.observation.idNonce
  scan : ScanSafe p linked s r.findChild r.observation.scan
  encode : StoreSafe store linked s r.observation.encode

theorem Recording.safe (entry : Entry layout ordinary p linked s initial)
    (r : Recording plan p copy store linked s initial out code t) : Safe r := by
  obtain ⟨_, _, _, _, _, _, _, _, sender, _, endpoint, _⟩ := r.identity.trace
  exact ⟨r.wrapper_safe entry, sender.safe entry, endpoint.safe entry, r.iv.safe entry,
    r.protocol.safe entry, r.nonce.safe entry, r.draw.safe entry, r.scan_safe entry, r.store_safe entry⟩

end Discv5.ChallengeNew.RISCV64
