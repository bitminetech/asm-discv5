import Models.Discv5NodesRecordLayout
import ImportedProofs.Discv5OnNodes.Counter

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open OnPong (top own outer reserve Below Bounds borrow)
open Crypto.Baseline (Address)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m : Arm64.Memory}
  {x : Item} {j : Nat} {code : Address → Prop} {q : Address}

def machine (l : Layout) : OnAddNode.Target :=
  match l.isa with
  | .arm64 => .arm64
  | .x86_64 => .x86_64
  | .riscv64 => .riscv64

def entrySP (l : Layout) : Word := top l - num l.linkBytes

def visitLayout (l : Layout) (i : Input) (j : Nat) (x : Item) : NodesRecord.Layout :=
  ⟨machine l,native l.scratch,native l.actions,l.state,entrySP l,indexOf i,selected i,x,
    i.query.offset.toNat + 32*j,1280⟩

theorem item_addr (l : Layout) (i : Input) (j : Nat) (x : Item) :
    (visitLayout l i j x).item.base = location l i.query j := by
  change l.scratch.base + 23776#64 + num (i.query.offset.toNat + 32*j) =
    l.scratch.base + 23776#64 + i.query.offset + num (32*j)
  rw [← num_add,← BitVec.add_assoc]
  rw [num,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem request_addr (l : Layout) (i : Input) (j : Nat) (x : Item) :
    (visitLayout l i j x).request.base = (record l (indexOf i)).base := rfl

theorem stack_capacity (l : Layout) : NodesRecord.depth (machine l) ≤ l.depth ∧
    l.depth < 2^64 ∧ l.linkBytes ≤ 8 := by
  simp only [Layout.depth,Layout.frame,Layout.own,Layout.linkBytes,PacketEncode.Frame.depth,
    PacketEncode.Frame.linkSize,machine]
  cases l.isa <;> simp [NodesRecord.depth,NodesRecord.frameBytes,OnAddNode.Target.linkBytes,
    OnAddNode.Target.localBytes,OnAddNode.Target.decoderBytes]

theorem stack_top (g : Bounds l code) :
    l.sp.toNat + l.linkBytes ≤ (top l).toNat := by
  rw [g.top_nat]
  change l.sp.toNat + l.linkBytes ≤ (LookupStart.top l).toNat + (LookupStart.own l).bytes
  rw [g.child.top_nat]
  omega

theorem sp_nat (g : Bounds l code) :
    (entrySP l).toNat + l.linkBytes = (top l).toNat := by
  have lo := stack_top g
  have size := (stack_capacity l).2.2
  have eq : (num l.linkBytes).toNat = l.linkBytes := num_nat (by omega)
  rw [entrySP,BitVec.toNat_sub_of_le (by change (num l.linkBytes).toNat ≤ (top l).toNat; omega),eq]
  omega

theorem stack_range (g : Bounds l code) (v : l.Valid d) :
    NodesRecord.depth (machine l) ≤ (entrySP l).toNat := by
  have low := stack_top g
  have eq := sp_nat g
  have room := v.stackRoom
  have high := (stack_capacity l).1
  omega

theorem stack_placed (g : Bounds l code) (v : l.Valid d)
    (hit : (visitLayout l i j x).stack.Contains q) : Below l q ∨ l.stack.Contains q := by
  have low := stack_top g
  have eq := sp_nat g
  have room := v.stackRoom
  obtain ⟨high,fit,_⟩ := stack_capacity l
  have depth := stack_range g v
  let n := NodesRecord.depth (machine l)
  have sn : (num n).toNat = n := Nat.mod_eq_of_lt (by unfold n; omega)
  have ln : (num l.depth).toNat = l.depth := Nat.mod_eq_of_lt fit
  change (entrySP l - num n).toNat ≤ q.toNat ∧ q.toNat < (entrySP l - num n).toNat + n at hit
  rw [BitVec.toNat_sub_of_le (by change (num n).toNat ≤ (entrySP l).toNat; rw [sn]; exact depth),sn] at hit
  by_cases h : l.sp.toNat ≤ q.toNat
  · exact .inl ⟨h,by omega⟩
  right
  change (l.sp - num l.depth).toNat ≤ q.toNat ∧ q.toNat < (l.sp - num l.depth).toNat + (l.depth+l.linkBytes)
  rw [BitVec.toNat_sub_of_le (by change (num l.depth).toNat ≤ l.sp.toNat; omega),ln]
  unfold n at hit
  omega

end Discv5.OnNodes
