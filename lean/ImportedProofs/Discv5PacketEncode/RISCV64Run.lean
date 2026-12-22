import ImportedProofs.Discv5PacketEncode.RISCV64Contract

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

theorem Entry.outside (c : Entry linked p base l f i text s) {q : Address}
    (hit : (stack s).Contains q) : f.stack.Contains q := by
  apply c.w.stack.local_range (size := 2464) (by rw [Frame.depth,c.arch]; decide)
  rw [c.ptr]
  exact hit

open Discv5.Reseed.RISCV64 (Populated put_populated)

private theorem args_populated (p : Placement) (base : Address) (l : Layout) (s : Machine) (i : Input)
    (live : Populated s) : Populated (initialArgs p base l s i) := by
  have saved (n : Nat) : Populated (pushState p s base n) := by
    induction n with
    | zero =>
      unfold pushState allocated combined highPart advanceData
      iterate 9 apply put_populated
      exact live
    | succ n ih =>
      rw [pushState]
      exact put_populated _ _ _ (put_populated _ _ _ ih)
  unfold initialArgs inputs input21 input20 input19 input18 input17 input16 advanceData
  iterate 21 apply put_populated
  exact saved 13

theorem Entry.rejected (c : Entry linked p base l f i text s) (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (bad : (l.statusChoice i).status ≠ 0) :
    ∃ tr out, Execution linked p base l f i text peer tick s tr out ∧
      Ambient p s out ∧ Restored s out ∧ Outcome p l f i text s out := by
  have distinct : DistinctSlots p s := by
    intro x y hx hy eq
    exact c.unique x (.inr (.inl (c.outside hx))) y (.inl (c.outside hy)) (congrArg BitVec.toNat eq)
  obtain ⟨_,ops,out,exactOps,path,pc,status,sp,regs,gp,tp,same,v,route,returned,exactOut⟩ :=
    rejected_run c.w.valid c.entry c.region c.data distinct c.rejection bad
  have stable : StackChanges l f text (ramView p s) (ramView p out) := by
    intro q on away
    have off : ¬OwnsPhysical p s (p.physical q) := by
      rintro ⟨y,h,e⟩
      have mem := c.outside h
      exact away ((c.unique q on y (.inl mem) (congrArg BitVec.toNat e)).symm ▸ mem)
    change (out.mem[(p.physical q).toNat]?).getD 0 = (s.mem[(p.physical q).toNat]?).getD 0
    rw [same _ off]
  have initial := (entry_path c.entry c.data).2.2.1
  have k := initial.stable.1
  have before : Ambient p s (initialArgs p base l s i) :=
    ⟨initial.system,congrArg Prod.fst initial.fixed,congrArg Prod.snd initial.fixed,
      args_populated _ _ _ _ _,initial.stable.2,k.tags,k.effects,k.cycles,k.nondeterminism⟩
  have last := returned.stable.1
  have after : Ambient p v out :=
    ⟨returned.system,congrArg Prod.fst returned.fixed,congrArg Prod.snd returned.fixed,
      by rw [exactOut]; exact exit_populated s v base,
      returned.stable.2,last.tags,last.effects,last.cycles,last.nondeterminism⟩
  exact ⟨.failed ops,out,⟨bad,exactOps,path⟩,(before.trans (route.ambient p)).trans after,⟨pc,sp,regs,Prod.ext gp tp⟩,
    (l.statusChoice i).status,status,failed_result c.w rfl bad stable⟩

theorem Entry.run_success (c : Entry linked p base l f i text s) (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (ok : (l.statusChoice i).status = 0) :
    ∃ tr out, Execution linked p base l f i text peer tick s tr out ∧
      Ambient p s out ∧ Restored s out ∧ Outcome p l f i text s out := by
  have chosen : ∃ h n, l.statusChoice i = .write h n := by
    cases h : l.statusChoice i <;> rw [h] at ok
    · exact False.elim ((by decide : (6 : Address) ≠ 0) ok)
    · exact False.elim ((by decide : (1 : Address) ≠ 0) ok)
    · exact ⟨_,_,rfl⟩
  obtain ⟨h,n,choice⟩ := chosen
  obtain ⟨a,tr,out,prepared,clearSize,wireSize,reference,path,prior,pc,sp,code,regs,kept,ambient,outputs,frame⟩ :=
    success_run copy store c.w c.arch c.ptr c.entry c.region c.data choice c.input
      (c.host ok) (c.cipher ok) (c.restore ok) peer tick
  have publicSize : l.statusChoice i = .write (clear i a).size (resultBytes i a).size := by
    rw [choice,clearSize,wireSize]
  exact ⟨.written tr,out,⟨a,prepared,publicSize,path⟩,ambient,⟨pc,sp,regs,kept⟩,
    0,code,written_result c.w rfl prepared reference prior frame outputs⟩

theorem Entry.run_ambient (c : Entry linked p base l f i text s) (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) :
    ∃ tr out, Execution linked p base l f i text peer tick s tr out ∧
      Ambient p s out ∧ Restored s out ∧ Outcome p l f i text s out := by
  by_cases ok : (l.statusChoice i).status = 0
  · exact c.run_success copy store peer tick ok
  · exact c.rejected peer tick ok

theorem Entry.run (c : Entry linked p base l f i text s) (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) :
    ∃ tr out, Execution linked p base l f i text peer tick s tr out ∧
      Restored s out ∧ Outcome p l f i text s out := by
  obtain ⟨tr,out,run,_,result⟩ := c.run_ambient copy store peer tick
  exact ⟨tr,out,run,result⟩

end Discv5.PacketEncode.RISCV64
