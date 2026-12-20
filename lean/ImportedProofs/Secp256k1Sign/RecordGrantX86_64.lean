import ImportedProofs.Secp256k1Sign.RecordAdvanceX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Discv5.Baseline (Address Region)
open Discv5.RLPBytes.X86_64 (Authority ImageLoaded memoryImage byteImage code returnSlot
  continuation Access output)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 27000
set_option maxHeartbeats 1900000

def bytePC (base : Val) := base + BitVec.ofInt 64 (-0x1470)
def resume (base : Val) (part : Part) := base + BitVec.ofNat 64 (site part.edge + 5)
def byteCode (base : Val) : Region := ⟨bytePC base,109⟩
def stackCell (work : Val) : Region := ⟨work - 8#64,8⟩

structure LoopGrant (a : Authority) (base state work : Address) : Prop extends Space state work where
  push : ReturnSpace state work work
  valid : (byteCode base).Valid
  cellValid : (stackCell work).Valid
  awayCode : (byteCode base).Disjoint ⟨work,2112⟩
  awayStack : (stackCell work).Disjoint ⟨work,2112⟩
  awayPush : (byteCode base).Disjoint (stackCell work)
  aligned : (work - 8#64).toNat % 16 = 8
  canonicalSP : canonical work = true
  branchEnd : canonical (base + 95) = true
  branchLoop : canonical (base + 35) = true
  codeCanonical : ∀ j < 109, canonical (bytePC base + BitVec.ofNat 64 j) = true
  codeExec : ∀ q, (byteCode base).Contains q → a.executable q
  writable : ∀ q, (⟨work,2112⟩ : Region).Contains q → a.writable q
  readable : ∀ q, (⟨state,2096⟩ : Region).Contains q → a.readable q
  stackReadable : ∀ q, (stackCell work).Contains q → a.readable q
  back : ∀ part, canonical (resume base part) = true ∧
    ¬(byteCode base).Contains (resume base part) ∧ a.executable (resume base part)

variable {a : Authority} {base state work : Val} {l : LinkLayout} {s t u : Cpu}
    {x : Input} {i : Nat} {e : EntrySet.Entry} {part : Part}

theorem keep_image {m n : Mem} (loaded : ImageLoaded (bytePC base) m)
    (same : ∀ q, (byteCode base).Contains q → n.read q = m.read q)
    (fit : (byteCode base).Valid) : ImageLoaded (bytePC base) n := by
  refine Eq.trans ?_ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro j hit
  have bound := List.mem_range.mp hit
  have len : byteImage.length = 109 := by decide +kernel
  rw [len] at bound
  exact congrArg UInt8.ofBitVec (same _ (offset_in fit bound))

theorem LoopGrant.window (g : LoopGrant a base state work)
    (prep : FieldArgs part s t) (loaded : ImageLoaded (bytePC base) s.mem)
    (sp : s.regs.rsp = work) (df : t.flags.df = false)
    (ret : continuation (enter part.edge l base t) = resume base part) :
    FieldWindow a state work (enter part.edge l base t) := by
  let u := enter part.edge l base t
  have pc : u.rip = bytePC base := by cases part <;> rfl
  have stack : u.regs.rsp = work - 8#64 := congrArg (fun p : Val => p - 8#64) (prep.stack.trans sp)
  have image : ImageLoaded (bytePC base) u.mem := by
    apply keep_image loaded _ g.valid
    intro q inside
    change (t.mem.writeSize .q (t.regs.rsp - 8#64) _).read q = _
    rw [prep.memory,prep.stack,sp]
    apply push_preserves
    rintro j hj rfl
    exact g.awayPush _ inside (offset_in g.cellValid hj)
  have codeEq : code u = byteCode base := congrArg (fun p => (⟨p,109⟩ : Region)) pc
  have stackEq : returnSlot u = stackCell work := congrArg (fun p => (⟨p,8⟩ : Region)) stack
  obtain ⟨canonicalRet,outside,exec⟩ := g.back part
  change FieldWindow a state work u
  refine ⟨g.toSpace,prep.live,pc.symm ▸ image,codeEq.symm ▸ g.valid,stackEq.symm ▸ g.cellValid,
    codeEq.symm ▸ g.awayCode,stackEq.symm ▸ g.awayStack,?_,df,?_,?_,ret.symm ▸ canonicalRet,
    ?_,g.writable,g.readable,?_,?_,ret.symm ▸ exec⟩
  · rw [stack];exact g.aligned
  · rw [stack,BitVec.sub_add_cancel];exact g.canonicalSP
  · rw [pc];exact g.codeCanonical
  · rw [codeEq];exact g.codeExec
  · rw [stackEq];exact g.stackReadable
  · rw [codeEq,ret];exact outside

theorem LoopGrant.after (g : LoopGrant a base state work) {sk : Vector UInt8 32} {events : List Access}
    (window : FieldWindow a state work u) (pc : u.rip = bytePC base)
    (pos : FieldPosition state work x sk i e part u)
    (done : EncodedField a (part.contents e) u t events) :
    ImageLoaded (bytePC base) t.mem := by
  have loaded := window.loaded
  rw [pc] at loaded
  apply keep_image loaded _ g.valid
  intro q inside
  apply done.frame
  rw [pos.sizes.2]
  exact fun write => g.awayCode q inside ((g.toSpace.field_regions pos.iteration part).2.1.contained q write)

theorem args_direction (s : Cpu) (part : Part) (live : s.ms = none) :
    (execute (args part) s).flags.df = s.flags.df := by
  simp only [args,execute,List.foldl_cons,List.foldl_nil]
  rw [Crypto.Poly1305.X86_64.move_effect _ .rdi .rax live, step_lea .q .rsi _ (by exact live) rfl,
    step_movx_memsrc .zero .d .b .rdx _ (by exact live) rfl]

end Discv5.RecordBuild.X86_64
