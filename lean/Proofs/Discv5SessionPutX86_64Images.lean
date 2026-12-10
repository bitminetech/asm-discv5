import Proofs.Discv5SessionPutX86_64MemoryStep
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def ImageByte (base q : Address) : Prop :=
  (∃ i < Image.x86_64.length, q = base + BitVec.ofNat 64 i) ∨
  (∃ i < Discv5.SessionFind.Image.x86_64.length, q = findTarget base + BitVec.ofNat 64 i) ∨
  (∃ i < Discv5.Model.ByteEqual.Image.x86_64Bytes.length, q = equalTarget base + BitVec.ofNat 64 i) ∨
  (∃ i < Discv5.Copy.Image.x86_64.length, q = copyTarget base + BitVec.ofNat 64 i)

theorem images_transfer (base : Address) (s t : Cpu) (loaded : Images base s)
    (same : ∀ q, ImageByte base q → t.mem.read q = s.mem.read q) : Images base t := by
  constructor
  · unfold ImageLoaded memoryImage at *
    apply Eq.trans _ loaded.1
    apply List.map_congr_left
    intro i hi
    rw [same _ (Or.inl ⟨i, List.mem_range.mp hi, rfl⟩)]
  constructor
  · unfold Discv5.SessionFind.X86_64.ImageLoaded Discv5.SessionFind.X86_64.memoryImage at *
    apply Eq.trans _ loaded.2.1
    apply List.map_congr_left
    intro i hi
    rw [same _ (Or.inr (Or.inl ⟨i, List.mem_range.mp hi, rfl⟩))]
  constructor
  · intro site
    have bound : Discv5.Model.ByteEqual.X86_64.offsets[site.val]! +
        Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len ≤
          Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by
      have all : ∀ site : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[site.val]! +
          Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len ≤
            Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
      exact all site
    unfold Discv5.Model.ByteEqual.X86_64.codeBytes
    apply Eq.trans _ (loaded.2.2.1 site)
    apply List.map_congr_left
    intro j hj
    have jBound := List.mem_range.mp hj
    have eq : equalTarget base + BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[site.val]! +
          BitVec.ofNat 64 j =
        equalTarget base + BitVec.ofNat 64 (Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + j) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [eq, same _ (Or.inr (Or.inr (Or.inl ⟨_, by omega, rfl⟩)))]

  · unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage at *
    apply Eq.trans _ loaded.2.2.2
    apply List.map_congr_left
    intro i hi
    rw [same _ (Or.inr (Or.inr (Or.inr ⟨i, List.mem_range.mp hi, rfl⟩)))]


def CodeWriteSafe (base : Address) (e : Access) : Prop :=
  ∀ p n, e.write = some (p, n) → ∀ j < n, ¬ImageByte base (p + BitVec.ofNat 64 j)


def WriteBound (s : Cpu) (e : Access) : Prop :=
  ∀ p n, e.write = some (p, n) → ∀ j < n,
    (Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains (p + BitVec.ofNat 64 j) ∨
    (Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains (p + BitVec.ofNat 64 j)

def ImagesSeparate (s : Cpu) : Prop :=
  ∀ q, ImageByte s.rip q →
    ¬(Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains q ∧
    ¬(Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q

theorem bounded_write_safe (s : Cpu) (e : Access) (separate : ImagesSeparate s)
    (bound : WriteBound s e) : CodeWriteSafe s.rip e := by
  intro p n write j hj inImage
  have apart := separate _ inImage
  rcases bound p n write j hj with stack | output
  · exact apart.1 stack
  · exact apart.2 output

theorem classified_replay_of_safe_writes {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (images : Images base s) (clear : s.flags.df = false)
    (safe : ∀ e ∈ events, CodeWriteSafe base e) : ClassifiedReplay base stop s events t := by
  induction run with
  | done => exact .done _
  | @next u v i tail live away fetched rest ih =>
    have classified := fetched_classified images.1 images.2.1 images.2.2.1 fetched
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false := by
      exact (congrArg (fun x => x.2.2.2.2.2.1) ambient).trans clear
    have nextImages : Images base (step i u) := by
      apply images_transfer base u (step i u) images
      intro q inImage
      apply memory_step_frame (classified_memory_form classified) live clear
      intro p n write j hj equal
      exact (safe _ (List.mem_cons_self ..) p n write j hj) (equal ▸ inImage)
    exact .next live away fetched classified
      (ih nextImages nextClear (fun e member => safe e (List.mem_cons_of_mem _ member)))

theorem replay_ambient_of_safe_writes {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (images : Images base s) (clear : s.flags.df = false)
    (safe : ∀ e ∈ events, CodeWriteSafe base e) : Ambient t = Ambient s :=
  (classified_replay_of_safe_writes run images clear safe).ambient clear

end Discv5.SessionPut.X86_64
