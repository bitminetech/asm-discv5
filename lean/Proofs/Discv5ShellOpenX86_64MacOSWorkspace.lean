import Proofs.Discv5ShellOpenX86_64MacOSInitialize

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.Bucket.X86_64 (offset_in read_word_unchanged writeN_outside)

def Confined (s : Cpu) (m m' : Mem) : Prop :=
  ∀ a, ¬ (workArea s).Contains a → m'.read a = m.read a

omit host in
theorem Confined.trans {a b d : Mem} (ab : Confined s a b) (bd : Confined s b d) :
    Confined s a d := fun x h => (bd x h).trans (ab x h)

omit host in
theorem Confined.localFrame {m m'} (h : Confined s m m') : LocalFrame s m m' :=
  fun _ away => h _ (fun inside => away (.inl inside))

omit host in
theorem workInFrame {a : Val} (inside : (workArea s).Contains a) : (frame s.regs.rsp).Contains a := by
  change _ ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 208#64).toNat + 160 at inside
  exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left (by decide : 160 ≤ 208) _)⟩

theorem Working.confined (w : Working s t v) (e : Entry g ep s)
    (live : u.ms = none) (sp : u.regs.rsp = t.regs.rsp) (src : u.regs.rbx = t.regs.rbx)
    (ctx : u.regs.rbp = t.regs.rbp) (evt : u.regs.r12 = t.regs.r12)
    (mem : Confined s t.mem u.mem) : Working s u v := by
  refine ⟨live, sp.trans w.stack, src.trans w.input, ctx.trans w.ctx, evt.trans w.event,
    LocalFrame.weak w.frame mem.localFrame, w.saved.preserve e mem.localFrame, ?_, ?_⟩
  · intro j lo hi
    refine (mem _ ?_).trans (w.tail j lo hi)
    intro hit
    exact e.frameApart _ (workInFrame hit)
      (offset_in (e.regionsValid (context s) (by simp)) hi)
  · rw [← w.output]
    funext i
    apply read_word_unchanged
    intro j hj
    apply mem
    intro hit
    have here := i.within e hj
    unfold Cell.region at here
    split at here
    · exact e.frameApart _ (workInFrame hit) here
    · exact e.outputApart _ (workInFrame hit) here

theorem workspace (e : Entry g ep s) {off width : Nat} (fit : off + width ≤ 152) :
    ∀ i < width, (workArea s).Contains (localBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  fun _ hi => workArea_span e (width := 200) (off := off) (by decide) (by omega) (by omega)

theorem confinedStore (e : Entry g ep s) {off width : Nat} (fit : off + width ≤ 152)
    (m : Mem) (x : Val) :
    Confined s m (m.writeN (localBase s + BitVec.ofNat 64 off) x width) :=
  fun _ away => writeN_outside _ _ _ _ _ (fun i hi eq => away (eq.symm ▸ workspace e fit i hi))

theorem stackRead (e : Entry g ep s) (off width : Nat) (fit : off + width ≤ 152) :
    ReadsSpan s (localBase s + BitVec.ofNat 64 off) width :=
  fun i hi => .inl (workInFrame (workspace e fit i hi))

theorem stackWrite (e : Entry g ep s) (off width : Nat) (fit : off + width ≤ 152) :
    WritesSpan s (localBase s + BitVec.ofNat 64 off) width :=
  fun i hi => .inl (workInFrame (workspace e fit i hi))

end Discv5.ShellOpen.X86_64.MacOS
