import Proofs.Discv5ShellCloseX86_64MacOSHelper

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable release)
open Discv5.ShellClose.MacOS (Close Completion contextBorrow)

private theorem bindBefore {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) : loader.binderAPI ≠ continuation s := by
  have apart := entry.distinctReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  exact Ne.symm apart.1.2

private theorem closeBefore {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) : loader.closeAPI ≠ continuation s := by
  have apart := entry.distinctReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  exact Ne.symm apart.1.1

theorem executeBind {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu} (entry : Entry g loader owned table s)
    (live : u.ms = none) (pc : u.rip = loader.binderAPI) (args : BindArguments s.rip u) :
    Prefix s.rip (continuation s) loader regs c u [bindEvent s.rip u] (binderReturn s.rip loader regs u) :=
  .next (.bind live (pc ▸ bindBefore entry) pc args) (.empty _)

theorem executeClose {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u : Cpu} (entry : Entry g loader owned table s)
    (live : u.ms = none) (pc : u.rip = loader.closeAPI)
    (ret : u.mem.readSize .q u.regs.rsp = resume s.rip) :
    Prefix s.rip (continuation s) loader regs c u [closeEvent u] (closeReturn regs c u) :=
  .next (.close live (pc ▸ closeBefore entry) pc ret) (.empty _)

theorem close_causal {g : Grants} {loader : Loader} {socket : Socket} {table : DescriptorTable}
    {c : Completion} {s u : Cpu} (entry : Entry g loader (some socket) table s)
    (dispatch : u.rip = loader.closeAPI) (fd : u.regs.rdi = socket.fd) :
    closeEvent u = ⟨loader.closeAPI, 0, [(u.regs.rsp, 8)], [], some (.close socket.fd)⟩ ∧
    Close .idle table (.issued socket) table ∧
    Close (.issued socket) table (.detached socket) (release table socket) ∧
    Close (.detached socket) (release table socket) (.returned socket c) (release table socket) ∧
    contextBorrow (.issued socket) = [] ∧ contextBorrow (.detached socket) = [] ∧
    contextBorrow (.returned socket c) = [] := by
  refine ⟨?_, .issue _ _ entry.owns, .detach _ _ entry.owns, .complete _ _ _ ?_, rfl, rfl, rfl⟩
  · simp [closeEvent, dispatch, fd]
  · simp [release]

end Discv5.ShellClose.X86_64.MacOS
