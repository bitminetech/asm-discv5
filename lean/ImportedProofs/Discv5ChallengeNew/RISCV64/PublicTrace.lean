import ImportedProofs.Discv5ChallengeNew.RISCV64.Recording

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

theorem Recording.public (entry : Entry layout ordinary p linked s initial)
    (entry' : Entry layout ordinary p linked t initial')
    (same : SamePublic s t)
    (left : Recording plan p copy store linked s initial out code final)
    (right : Recording plan' p copy store linked t initial' out' code' final') :
    left.observation = right.observation := by
  have first := left.iv.public same right.iv
  have second := left.draw.public same right.draw
  obtain ⟨scan, branch, selection⟩ := left.search.public entry entry' same right.search
  have encode := left.encode.public same left.search.store right.search.store
    left.search.state.native right.search.state.native right.encode
  have clock : localData clockBlock left.stamp = localData clockBlock right.stamp := by
    rw [localData, localData, clock_accesses, clock_accesses, left.identity.locals.ctx,
      right.identity.locals.ctx, left.identity.locals.dst, right.identity.locals.dst, same.scratch, same.dest]
  have prologue : localData prologueBlock s = localData prologueBlock t := by
    rw [localData, localData, prologue_accesses, prologue_accesses, same.frame, same.scratch]
  have fixed : localData nonceBlock (copyResult layout (protocolNext linked left.u) left.protocolLast) =
      localData nonceBlock (copyResult layout (protocolNext linked right.u) right.protocolLast) := by
    rw [localData, localData, nonce_accesses, nonce_accesses, left.protocol.post.cursor,
      right.protocol.post.cursor, same.dest]
  have size : localData idNonceBlock left.v = localData idNonceBlock right.v := by
    rw [localData, localData, idNonce_accesses, idNonce_accesses, left.header.cursor,
      right.header.cursor, same.cell_eq]
  have restore : localData restoreBlock (afterLookup layout left.last (beforeStore linked left.selected)) =
      localData restoreBlock (afterLookup layout right.last (beforeStore linked right.selected)) := by
    rw [localData, localData, restore_accesses, restore_accesses, left.encode.post.sp,
      right.encode.post.sp, same.frame]
  unfold Recording.observation observe
  rw [same.link, prologue, same.copy_trace linked .sender, same.copy_trace linked .endpoint, clock,
    first, same.copy_trace linked .protocol, fixed, same.copy_trace linked .nonce, size, second,
    scan, branch, selection, encode, restore]

theorem Recording.length (r : Recording plan p copy store linked s initial out code final) :
    code.length = 485 + drawCost + 144 + (8 + drawCost) + 3 +
      r.observation.scan.length + r.observation.branch.length + 4 + 51 + 15 := by
  have count : r.scanCode.length = (fullTrace p r.findChild (lookupBase linked)).length := by
    have path := r.search.actual
    suffices ∀ {m ws code events out}, LookupRun layout ordinary (lookupBase linked) m ws code events out →
        code.length = events.length from this path
    intro m ws code events out run
    induction run with
    | done => rfl
    | next _ _ ih => simp only [List.length_cons, ih]
  rw [congrArg List.length r.join, List.length_append, List.length_append, List.length_append,
    r.first.length, r.header.length, r.second.length, r.tailCodeEq]
  simp only [tailCode, searchCode, finishSearchCode, List.length_append, r.encode.length,
    r.encode.cost, show returnCode.length = 15 from rfl, show (setupCode findBlock 6).length = 3 from rfl,
    show (setupCode sequenceBlock 7).length = 4 from rfl, count, Recording.observation, observe]
  omega

end Discv5.ChallengeNew.RISCV64
