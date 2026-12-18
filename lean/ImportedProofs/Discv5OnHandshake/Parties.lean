import ImportedProofs.Discv5OnHandshake.Concatenate

namespace Discv5.OnHandshake

open SendMessage (Layout Within)
open Crypto.Baseline (Region)
open OnMessagePacket (callSP)

def narrow (r : Region) : Baseline.Region := ⟨r.base,r.bytes⟩

variable {l : Layout} {d : SendMessage.Input} {q : Pointers}

theorem Party.arguments (side : Party)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    side.port.arguments q = [(side.dst l).base,(side.src l).base,32] := by
  cases side <;> simp only [Party.port,Port.arguments,work,state] <;> rfl

theorem Party.widths (side : Party) (l : Layout) :
    (side.src l).bytes = 32 ∧ (side.dst l).bytes = 32 := by
  cases side <;> exact ⟨rfl,rfl⟩

theorem Party.regions (side : Party) (v : l.Valid d) :
    (narrow (side.src l)).Valid ∧ (narrow (side.dst l)).Valid ∧
    (narrow (side.src l)).Disjoint (narrow (side.dst l)) := by
  obtain ⟨src,dst,sep⟩ := side.bounds v
  exact ⟨src.1,dst.1,fun p a b => sep p ⟨a,b⟩⟩

theorem link_region (v : l.Valid d) (arch : l.isa = .x86_64) :
    Within ⟨callSP l,8⟩ l.stack := by
  have low : l.stack.base.toNat = l.sp.toNat - l.depth :=
    OnMessagePacket.lower_stack v (Nat.le_refl _)
  have size : l.stack.bytes = l.depth + l.linkBytes := rfl
  have base : (callSP l).toNat = l.sp.toNat - (OnMessagePacket.saveDepth l + l.linkBytes) :=
    OnMessagePacket.lower_stack v (OnMessagePacket.save_depth l)
  have bytes : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  have fit := OnMessagePacket.save_depth l
  have depth := v.stackRoom
  have top := l.sp.isLt
  constructor
  · change (callSP l).toNat + 8 ≤ 2^64
    omega
  · intro p hp
    change (callSP l).toNat ≤ p.toNat ∧ p.toNat < (callSP l).toNat + 8 at hp
    unfold Region.Contains
    omega

end Discv5.OnHandshake
