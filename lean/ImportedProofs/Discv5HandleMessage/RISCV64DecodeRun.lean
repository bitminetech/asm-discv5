import ImportedProofs.Discv5HandleMessage.RISCV64Hold

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1100000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open Crypto.Baseline (Authority)
open Rlp.Baseline (Event SafeTrace)
open OnPong.RISCV64 (Returned)
variable {m : Arm64.Memory} {pl : Rlp.Baseline.Placement} {auth : Authority} {d : SendMessage.Input}
  {size : RLPDecode.Site.admits .message body}

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
open Discv5.RLPDecode.RISCV64User (Input BatchLocalPath)
variable {layout : TranslatedMemory} {ram : Address → Prop} {cpu : CPU}

theorem prepare_view (v : l.Valid d)
    (small : body.size ≤ 1279) (same : layout.backing = p.physical)
    (seen : ∀ q, l.scratch.Contains q → layout.observed q)
    (measured : VirtualState layout s cpu) (data : Prepared l m body (ramView p s).read8) :
    Prepared l m body cpu.mem.read8 := by
  have physical (q : Word) (inside : l.scratch.Contains q) :
      cpu.mem.read8 q = (ramView p s).read8 q := by
    have eq := measured.ram q (seen q inside)
    rw [same] at eq
    exact eq.symm
  constructor
  · intro j hj
    have area := encoded_inside v
    exact (physical _ (area.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      area.1 j (by change _ < 1304; omega)))).trans (data.input j hj)
  · intro j hj
    have area := items_inside v
    exact (physical _ (area.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      area.1 j (by change _ < 40984; omega)))).trans (data.output j hj)

theorem decode_run (v : l.Valid d) (tag : UInt8)
    (data : Prepared l m body cpu.mem.read8) (entry : Input (decoder l body size) pl auth cpu)
    (initial : VirtualState layout s cpu) (platform : PeerPlatform layout ram s cpu)
    (same : layout.backing = p.physical)
    (observed : ∀ q, pl.footprint (decoder l body size).call q → layout.observed q)
    (visible : ∀ q, ProtectedByte l q → layout.observed q)
    (peers : List (List (PeerWrite layout ram)))
    (count : peers.length = (parseTrace pl l body).length) :
    ∃ t asts u,
      BatchLocalPath layout ram s cpu peers asts (parseTrace pl l body) t u ∧
      asts.length = peers.length ∧ peers.length ≤ 2048 * (1 + body.size) ∧
      SafeTrace (decoder l body size).call pl auth [] (parseTrace pl l body) ∧
      (∀ e ∈ parseTrace pl l body, e.sp = pl.stack.base) ∧
      VirtualState layout t u ∧ SystemRegistersAgree s t ∧ NativeEffects s t ∧
      RAMFrame ram s t ∧ ((∀ batch ∈ peers, batch = []) → RAMFrame layout.owned s t) ∧
      Returned s t ∧ t.regs.get? .x10 = some (u.reg 10#5) ∧
      Envelope l (ramView p t) body tag (u.reg 10#5).toNat (inspect tag body) ∧
      Retained l (ramView p s) (ramView p t) ∧
      (∀ q, layout.observed q → ¬(OnPong.itemsArea l).Contains q →
        (ramView p t).read8 q = (ramView p s).read8 q) := by
  obtain ⟨t,asts,u,path,ticks,budget,safe,stack,after,sys,eff,frame,own,pc,kept,
      result,_,saved,_,_⟩ :=
    parser_progress (tag := tag) v data entry initial platform observed peers count
  obtain ⟨abi,status⟩ := parser_abi initial after (pc.trans entry.linkRegister.symm) kept
  have viewEq (t : Machine) : outputView layout t = ramView p t := by
    unfold outputView
    rw [same]; rfl
  rw [viewEq] at result
  have unchanged (q) (seen : layout.observed q) (outside : ¬(OnPong.itemsArea l).Contains q) :
      (ramView p t).read8 q = (ramView p s).read8 q := by
    have pre := initial.ram q seen
    have post := after.ram q seen
    rw [same] at pre post
    exact post.trans ((saved q outside).trans pre.symm)
  exact ⟨t,asts,u,path,ticks,budget,safe,stack,after,sys,eff,frame,own,abi,status,result,
    retained_of_bytes v (fun q hit => unchanged q (visible q hit) (hit.safe v).2.2),unchanged⟩

end Discv5.HandleMessage.RISCV64
