import Proofs.Discv5ShellReceiveMacOSX86ImportRun

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (ripJump)

/-- The loaded main executable uses the loader's resolved libSystem export
for each two-level symbol. Resolution is complete before wrapper entry. -/
structure ResolvedImports (base : Val) (exports : String → Val) (m : Mem) : Prop where
  trampoline : ∀ i ∈ intelImages, loaded m (rebaseAddress base i.trampoline) i.trampolineCode
  pointer : ∀ i ∈ intelImages,
    m.readSize .q (rebaseAddress base i.lazyPointer) = exports i.symbol
  callable : ∀ i ∈ intelImages, canonical (exports i.symbol) = true

theorem resolved_transfer {base : Val} {exports : String → Val} {s : Cpu}
    (mapped : ResolvedImports base exports s.mem) {i : Image UInt8}
    (image : i ∈ intelImages) (live : s.ms = none)
    (pc : s.rip = rebaseAddress base i.trampoline) :
    ImportedExec base i s [observe s (ripJump (i.lazyPointer - (i.trampoline + 6)))]
      (s.setRip (exports i.symbol)) := by
  let ins := ripJump (i.lazyPointer - (i.trampoline + 6))
  have result : step ins s = s.setRip (exports i.symbol) :=
    imported_stub base _ i s live pc (mapped.pointer i image) (mapped.callable i image)
  have tail : ImportedExec base i (step ins s) [] (s.setRip (exports i.symbol)) := by
    rw [result]
    exact .done _
  exact import_retire image (show (i.trampoline, i.trampolineCode, ins) ∈ importCode i by
    exact List.mem_cons_self ..) live pc (mapped.trampoline i image) tail

theorem imports_preserved {base : Val} {exports : String → Val} {before after : Mem}
    (mapped : ResolvedImports base exports before)
    (code : ∀ i ∈ intelImages, ∀ n < i.trampolineCode.length,
      after.read (rebaseAddress base i.trampoline + BitVec.ofNat 64 n) =
        before.read (rebaseAddress base i.trampoline + BitVec.ofNat 64 n))
    (slots : ∀ i ∈ intelImages, ∀ n < 8,
      after.read (rebaseAddress base i.lazyPointer + BitVec.ofNat 64 n) =
        before.read (rebaseAddress base i.lazyPointer + BitVec.ofNat 64 n)) :
    ResolvedImports base exports after := by
  refine ⟨?_, ?_, mapped.callable⟩
  · intro image member n inside
    exact (code image member n inside).trans (mapped.trampoline image member n inside)
  · intro image member
    calc
      _ = before.readSize .q (rebaseAddress base image.lazyPointer) := by
        apply Mem.readN_congr
        exact slots image member
      _ = _ := mapped.pointer image member

theorem resolved_transfer_peer {base : Val} {exports : String → Val} {s : Cpu}
    (mapped : ResolvedImports base exports s.mem) {i : Image UInt8}
    (image : i ∈ intelImages) (live : s.ms = none)
    (pc : s.rip = rebaseAddress base i.trampoline) (a : Val) (byte : BitVec 8)
    (code : ∀ item ∈ intelImages, ∀ n < item.trampolineCode.length,
      rebaseAddress base item.trampoline + BitVec.ofNat 64 n ≠ a)
    (slots : ∀ item ∈ intelImages, ∀ n < 8,
      rebaseAddress base item.lazyPointer + BitVec.ofNat 64 n ≠ a) :
    ImportedExec base i (patch s a byte)
      [observe s (ripJump (i.lazyPointer - (i.trampoline + 6)))]
      (patch (s.setRip (exports i.symbol)) a byte) := by
  have held : ResolvedImports base exports (patch s a byte).mem :=
    imports_preserved mapped
      (fun item member n fit => Discv5.ShellSend.X86_64.Linux.patch_outside _ _ _ _ (code item member n fit))
      (fun item member n fit => Discv5.ShellSend.X86_64.Linux.patch_outside _ _ _ _ (slots item member n fit))
  exact resolved_transfer held image live pc

end Discv5.ShellReceive.MacOS.X86_64
