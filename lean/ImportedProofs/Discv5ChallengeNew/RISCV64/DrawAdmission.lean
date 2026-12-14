import ImportedProofs.Discv5ChallengeNew.RISCV64.DigestAdmission
import ImportedProofs.Discv5ChallengeNew.RISCV64.DrawPath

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

inductive Draw where
  | iv | idNonce

def Draw.index : Draw → Fin 8
  | .iv => 2
  | .idNonce => 5

def Draw.offset : Draw → Nat
  | .iv => 72
  | .idNonce => 111

theorem Draw.fit (draw : Draw) : draw.offset + 16 ≤ 127 := by cases draw <;> decide

structure DrawImages (linked : LinkedImage) (s : CPU) : Prop where
  loaded : Discv5.Random.RISCV64.WrapperLoaded linked (randomBase (wrappedAddress linked)) s.mem
  exec : s.mem.canExec (randomBase (wrappedAddress linked)) 156 = true
  sha : RandomSHAImage linked s
  wrapperKey : ∀ a, (wrapperRegion linked).Contains a → ¬(randomKey s).Contains a
  shaKey : ∀ a, (callerImage (shaAddress linked)).Contains a → ¬(randomKey s).Contains a

structure DrawArgs (linked : LinkedImage) (s t : CPU) (draw : Draw) : Prop where
  pc : t.pc = randomBase (wrappedAddress linked)
  link : t.reg 1 = resumePC linked draw.index
  sp : t.reg 2 = frame s
  state : t.reg 10 = cpuRoot s
  dst : t.reg 11 = cell s draw.offset
  width : t.reg 12 = 16#64

noncomputable def drawChild (linked : LinkedImage) (s t : CPU) := childView (randomScope linked s t) t

theorem draw_stack (linked : LinkedImage) (s t : CPU) (sp : t.reg 2 = frame s) :
    (entered linked (drawChild linked s t)).reg 2 = digestStack s := by
  apply Eq.trans (entry_registers linked (drawChild linked s t)).1
  change t.reg 2 - 208#64 = frame s - 208#64
  rw [sp]

variable {draw : Draw}

theorem draw_admission (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy)
    (digest : DigestPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (images : DrawImages linked s) (aligned : (cpuRoot s).toNat % 8 = 0)
    (before : CallerState layout ordinary linked s initial m current)
    (args : DrawArgs linked s current draw) :
    RandomGrant layout ordinary copy linked (drawChild linked s current) m := by
  have even : (current.reg 1).toNat % 2 = 0 := by
    rw [args.link]
    cases draw <;> cases linked <;> decide +kernel
  have fit : draw.offset + 16 ≤ 136 := Nat.le_trans draw.fit (by decide)
  apply random_stage_grant entry before.resources before.native before.system before.physical
    args.sp args.state fit args.dst args.width args.pc even images.loaded images.exec
  apply random_deployment_from_native_copy entry before.resources args.sp args.state aligned
    fit args.dst args.width images.sha images.wrapperKey images.shaKey platform.backing platform.mapping
  dsimp only
  intro t q stack _ valid subset state system ram
  have inside := random_chunk_is_slot (current := drawChild linked s current) (linked := linked)
    entry.slotFits fit args.dst args.width
  exact digest_admission entry platform digest image state (before.system.trans system)
    (before.physical.trans ram) (stack.trans (draw_stack linked s current args.sp)) valid
    (fun a h => inside a (subset a h))

end Discv5.ChallengeNew.RISCV64
