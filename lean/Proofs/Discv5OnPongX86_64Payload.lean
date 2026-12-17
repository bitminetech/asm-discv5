import Proofs.Discv5OnPongX86_64Newer
namespace Discv5.OnPong.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def ipStartTrace (base addr : Address) : List Access := [event base 67,
  readEvent base 68 addr 8]

def ipStartState (base word : Address) (s : Cpu) :=
  let t68 := movePC s .rdi (s.regs.r12 + 32) (sitePC base 68)
  let t69 := movePC t68 .rsi word (sitePC base 69)
  t69

theorem ipStart_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 67 s)
    (location : s.regs.r13 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (ipStartTrace initial.rip addr) (ipStartState initial.rip word s) ∧
      Cursor initial 69 (ipStartState initial.rip word s) := by
  let t68 := movePC s .rdi (s.regs.r12 + 32) (sitePC initial.rip 68)
  obtain ⟨r67,c68⟩ := cur.leaAt (j := 68) entry .rdi .r12 32 5 rfl rfl
  change Cursor initial 68 t68 at c68
  have found : t68.regs.get .r13 + (8 : Address) = addr := location
  have wordAt : t68.mem.readSize .q addr = word := value
  have path := c68.loadAt (j := 69) entry .rsi .r13 8 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r68,c69⟩ := path
  exact ⟨r67.append (r68),c69⟩


def ipSource (base : Address) (s : Cpu) :=
  movePC s .rsi (s.regs.r15 + s.regs.rsi + 9408#64) (sitePC base 70)

theorem ipSource_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 69 s) :
    Replay initial.rip (continuation initial) s [event initial.rip 69] (ipSource initial.rip s) ∧
      Cursor initial 70 (ipSource initial.rip s) := by
  let src : Ea := {base := some .r15, index := some .rsi, scale := .s1, disp := 9408}
  have op : instructionAt 69 = ⟨.lea .q .rsi src,8⟩ := rfl
  refine ⟨cur.instruction entry ?_ ?_,rfl,cur.live,cur.image⟩
  · rw [op,step_lea .q .rsi _ cur.live rfl,cur.pc,site_add _ 69 70 _ rfl]
    simp [ipSource,movePC,Value.writeView_q,src,Ea.offset,Regs.get,Scale.toVal]
  · exact congrArg (fun p => (⟨p,8,none,none⟩ : Access)) cur.pc

end Discv5.OnPong.X86_64
