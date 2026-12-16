import ImportedProofs.Discv5SendMessage.Stamp

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)

/-- Each draw has its own destination. The eight-byte nonce suffix
    starts four bytes into the nonce and need not be word-aligned. -/
inductive DrawSite where
  | iv | nonce | suffix | key | message

def DrawSite.offset : DrawSite → Nat
  | .iv => 1200
  | .nonce => 1216
  | .suffix => 1220
  | .key => 13064
  | .message => 13120

def DrawSite.size : DrawSite → Nat
  | .iv | .key => 16
  | .nonce => 12
  | .suffix => 8
  | .message => 4

def DrawSite.region (d : DrawSite) (l : Layout) : Region :=
  Layout.atOffset l.scratch d.offset d.size

variable {l : Layout} {i : Input} {m n : Memory} {d : DrawSite}
    {code : Address → Prop} {x : Word}

theorem draw_size (d : DrawSite) : 0 < d.size ∧ d.size ≤ 32 ∧ d.offset + d.size ≤ 65536 := by
  cases d <;> decide

theorem draw_area (v : l.Valid i) (d : DrawSite) : Within (d.region l) l.scratch :=
  offset_within v.scratch.1 ((draw_size d).2.2.trans v.room) (draw_size d).1

theorem draw_stack (v : l.Valid i) {depth : Nat} (fit : depth ≤ l.frame.depth) :
    Within ⟨l.childSP-BitVec.ofNat 64 depth,depth⟩ l.frame.stack := by
  have child := Layout.child_stack v fit
  refine ⟨child.1,?_⟩
  have low := (Layout.frame_valid v).low_address
  change l.frame.low.toNat + l.frame.depth = l.childSP.toNat at low
  have loc : (l.childSP-BitVec.ofNat 64 depth).toNat + depth = l.childSP.toNat := by
    have bound := l.childSP.isLt
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  intro q h
  simp only [Region.Contains,PacketEncode.Frame.stack] at h ⊢
  omega

def drawWrites (l : Layout) (d : DrawSite) (q : Address) :=
  l.frame.stack.Contains q ∨ l.cursor.Contains q ∨ (d.region l).Contains q

structure DrawEffect (l : Layout) (i : Input) (code : Address → Prop) (m n : Memory)
    (d : DrawSite) (start : Word) : Prop where
  bytes : Bytes n (d.region l).base (draw i start d.size).toList
  generated : Generated l m n (start+1)
  next : Generator n l i (start+1)
  frame : Changes (scope l code).protected m n (drawWrites l d)

theorem draw_effect (v : l.Valid i) (g : Generator m l i x)
    (data : Bytes n (d.region l).base (draw i x d.size).toList)
    (cursor : n.read64 l.cursor.base = Random.Reference.finalCounter x d.size)
    (frame : Changes (scope l code).protected m n (drawWrites l d)) :
    DrawEffect l i code m n d x := by
  rw [one_draw _ (draw_size d).1 (draw_size d).2.1] at cursor
  have generated : Generated l m n (x+1) := by
    refine ⟨cursor,?_⟩
    intro q h outside
    apply frame q (writes_state l code q h)
    rintro (stack|count|out)
    · exact v.stackState q ⟨(Layout.frame_stack v).2 q stack,h⟩
    · exact outside count
    · exact v.stateScratch q ⟨h,(draw_area v d).2 q out⟩
  exact ⟨data,generated,generated.next v g,frame⟩

theorem DrawEffect.keeps (v : l.Valid i) (run : DrawEffect l i code m n d x)
    {r : Region} (inside : Within r l.scratch) (free : r.Disjoint (d.region l)) :
    SameBytes m n r := by
  apply run.frame.agree inside.1 (fun q h => .inr (.inr (.inr (.inl (inside.2 q h)))))
  rintro q h (stack|counter|out)
  · exact v.stackScratch q ⟨(Layout.frame_stack v).2 q stack,inside.2 q h⟩
  · exact v.stateScratch q ⟨(Layout.cursor_inside v).2 q counter,inside.2 q h⟩
  · exact free q ⟨h,out⟩

end Discv5.SendMessage
