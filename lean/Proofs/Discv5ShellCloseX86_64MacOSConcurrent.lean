import Proofs.Discv5ShellCloseX86_64MacOSGrants
import Proofs.Discv5ShellCloseX86_64MacOSEffects
import Proofs.Discv5ShellCloseX86_64LinuxPeerMemory

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellClose.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.Bucket.X86_64 (push_effect pop_effect call_effect)
open Discv5.ShellNow.X86_64.MacOS (fetch)

set_option maxRecDepth 5500
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

private def Outside (a p : Val) (n : Nat) : Prop :=
  ∀ i < n, a ≠ p + BitVec.ofNat 64 i

private theorem allowedOutside {g : Grants} {s : Cpu} {e : Observation} {a : Val}
    (peer : PeerByte g s a) (grant : Granted g s e) :
    (∀ p n, (p,n) ∈ e.reads → Outside a p n) ∧
      (∀ p n, (p,n) ∈ e.writes → Outside a p n) := by
  have away {r : Region} (member : r ∈ allowedRead s) : ¬ r.Contains a :=
    peer.1 _ (List.mem_append_right _ member)
  constructor
  · intro p n access i fit same
    obtain ⟨r, member, span⟩ := grant.2.1 p n access
    exact away member (same.symm ▸ (span i fit).1)
  · intro p n access i fit same
    obtain ⟨r, member, span⟩ := grant.2.2 p n access
    have inside := same.symm ▸ (span i fit).1
    simp only [allowedWrite, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact away (r := context s) (by simp [allowedRead]) (ctxIn inside)
    · exact away (by simp [allowedRead]) inside
    · exact away (by simp [allowedRead, loaderData]) inside

private theorem patchRead (u : Cpu) (a p : Val) (byte : BitVec 8) (safe : Outside a p 8) :
    (patch u a byte).mem.readSize .q p = u.mem.readSize .q p :=
  patch_readN u.mem a p byte 8 safe

private theorem patchWrite (u : Cpu) (a p v : Val) (byte : BitVec 8) (safe : Outside a p 8) :
    (patch u a byte).mem.writeSize .q p v = patchMemory (u.mem.writeSize .q p v) a byte :=
  patch_writeN u.mem a p v byte 8 safe

private theorem opcode_length (site : Site) : site.opcode.len = site.width := by
  cases site with
  | wrapper i => revert i; decide +kernel
  | stub => decide +kernel
  | helper i => revert i; decide +kernel
  | common i => revert i; decide +kernel

private theorem patchFetch {g : Grants} {s u : Cpu} {a : Val} {byte : BitVec 8} {site : Site}
    (peer : PeerByte g s a) (grant : Granted g s (observe u site.opcode)) :
    fetch (patch u a byte) site.width = fetch u site.width := by
  have length := opcode_length site
  obtain ⟨r, member, covered⟩ := grant.1 (by
    change site.opcode.len ≠ 0
    rw [length]
    exact Nat.ne_of_gt site.width_pos)
  apply List.map_congr_left
  intro i mem
  have hi : i < site.opcode.len := length.symm ▸ List.mem_range.mp mem
  have h : r.Contains (u.rip + BitVec.ofNat 64 i) := (covered i hi).1
  have outside : u.rip + BitVec.ofNat 64 i ≠ a := by
    intro eq
    exact peer.1 r (List.mem_append_left _ member) (eq ▸ h)
  rw [show (patch u a byte).rip = u.rip from rfl]
  rw [show (patch u a byte).mem.read (u.rip + BitVec.ofNat 64 i) =
    u.mem.read (u.rip + BitVec.ofNat 64 i) from patch_outside _ _ _ _ outside]

private theorem patchStep (u : Cpu) (site : Site) (a : Val) (byte : BitVec 8) (live : u.ms = none)
    (readable : ∀ p n, (p,n) ∈ (observe u site.opcode).reads → Outside a p n)
    (writable : ∀ p n, (p,n) ∈ (observe u site.opcode).writes → Outside a p n) :
    observe (patch u a byte) site.opcode = observe u site.opcode ∧
      step site.opcode (patch u a byte) = patch (step site.opcode u) a byte := by
  have main (n : Fin 23) :
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨
      n.val = 6 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 ∨ n.val = 11 ∨
      n.val = 12 ∨ n.val = 13 ∨ n.val = 14 ∨ n.val = 15 ∨ n.val = 16 ∨ n.val = 17 ∨
      n.val = 18 ∨ n.val = 19 ∨ n.val = 20 ∨ n.val = 21 ∨ n.val = 22 := by omega
  cases site
  case' wrapper n =>
    obtain ⟨n, fit⟩ := n
    have choice := main ⟨n,fit⟩
    dsimp only at choice
    rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' helper n =>
    obtain ⟨n,fit⟩ := n
    have choice : n = 0 ∨ n = 1 := by omega
    rcases choice with rfl | rfl
  case' common n =>
    obtain ⟨n,fit⟩ := n
    have choice : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases choice with rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ?_⟩
    have memRd : ∀ p, (p,8) ∈ (observe u _).reads → (patch u a byte).mem.readSize .q p = u.mem.readSize .q p :=
      fun p member => patchRead u a p byte (readable p 8 member)
    have memWr : ∀ p v, (p,8) ∈ (observe u _).writes → (patch u a byte).mem.writeSize .q p v =
        patchMemory (u.mem.writeSize .q p v) a byte :=
      fun p v member => patchWrite u a p v byte (writable p 8 member)
    first
    | rfl
    | simp [Site.opcode, Site.bytes, Site.section, Site.offset, Site.width, mainImage, mainWidths, mainOffsets,
        stubImage, helperImage, commonImage, decode, Discv5.ShellClock.X86_64.Macos.decode,
        observe, Ea.addr, Ea.offset, Regs.get, BitVec.add_zero] at memRd memWr
      try simp only [patch] at memRd memWr
      simp [Site.opcode, Site.bytes, Site.section, Site.offset, Site.width, mainImage, mainWidths, mainOffsets,
        stubImage, helperImage, commonImage, decode, Discv5.ShellClock.X86_64.Macos.decode,
        step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.halt, Cpu.readOperand, Cpu.writeOperand,
        wellFormed2, Operand.isMem, Cpu.readMem, Cpu.writeMem, Cpu.push, Cpu.popValue, Cpu.setFlags,
        Cpu.getReg, Cpu.setReg, Cpu.undefBit, Oracle.draw, Ea.addr, Ea.offset, Regs.get, Regs.set,
        patch, memRd, memWr] <;>
      try (split <;> simp_all [Cpu.halt, Cpu.setRipChecked])
  all_goals try (first | exact memWr _ _ rfl | exact memRd _ rfl)
  all_goals try (rw [memRd _ rfl])
  all_goals try (split <;> rfl)
  all_goals try (split <;> split <;> simp_all)

private theorem bindPatch (base : Val) (loader : Loader) (regs : Registers) (u : Cpu)
    (a : Val) (byte : BitVec 8) (writes : Outside a (lazySlot base) 8) :
    binderReturn base loader regs (patch u a byte) = patch (binderReturn base loader regs u) a byte := by
  have h := patchWrite u a (lazySlot base) loader.closeAPI byte writes
  simp only [binderReturn, Discv5.ShellNow.X86_64.MacOS.Completion.finish, patch, h]
  exact congrArg (fun m => {binderReturn base loader regs u with mem := m}) h

private theorem closePatch (regs : Registers) (c : Completion) (u : Cpu) (a : Val)
    (byte : BitVec 8) (reads : Outside a u.regs.rsp 8) :
    closeReturn regs c (patch u a byte) = patch (closeReturn regs c u) a byte := by
  have h := patchRead u a u.regs.rsp byte reads
  change (patchMemory u.mem a byte).readSize .q u.regs.rsp = _ at h
  simp only [closeReturn, Discv5.ShellNow.X86_64.MacOS.Completion.finish, patch, h]

private theorem Prefix.commute {g : Grants} {s u v : Cpu} {loader : Loader} {regs : Registers}
    {c : Completion} {a : Val} (byte : BitVec 8) (peer : PeerByte g s a) {events : List Observation}
    (run : Prefix s.rip (continuation s) loader regs c u events v)
    (granted : ∀ e ∈ events, Granted g s e) :
    Prefix s.rip (continuation s) loader regs c (patch u a byte) events (patch v a byte) := by
  induction run with
  | empty => exact .empty _
  | @next u v w event tail edge run ih =>
    have allows := granted event (by simp)
    have sides := allowedOutside peer allows
    have next := ih (fun e member => granted e (List.mem_cons_of_mem _ member))
    cases edge with
    | instruction site live before pc bytes =>
      obtain ⟨observation, transition⟩ := patchStep u site a byte live sides.1 sides.2
      have fetchSame := patchFetch peer (site := site) (byte := byte) allows
      rw [← observation]
      apply Prefix.next (.instruction (s := patch u a byte) site live before pc (fetchSame.trans bytes))
      exact transition.symm ▸ next
    | bind live before pc args =>
      have accessible := sides.1 u.regs.rsp 16 (by simp [bindEvent])
      have first : Outside a u.regs.rsp 8 := fun i fit => accessible i (by omega)
      have second : Outside a (u.regs.rsp + 8) 8 := by
        intro i fit
        change a ≠ u.regs.rsp + 8#64 + BitVec.ofNat 64 i
        rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
        exact accessible _ (by omega)
      have safe : BindArguments s.rip (patch u a byte) :=
        ⟨(patchRead _ _ _ _ first).trans args.1, (patchRead _ _ _ _ second).trans args.2⟩
      have transition := bindPatch s.rip loader regs u a byte (sides.2 _ _ (by simp [bindEvent]))
      exact .next (.bind live before pc safe) (transition.symm ▸ next)
    | close live before pc ret =>
      have outside := sides.1 u.regs.rsp 8 (by simp [closeEvent])
      have safe := (patchRead u a u.regs.rsp byte outside).trans ret
      exact .next (.close live before pc safe) ((closePatch regs c u a byte outside).symm ▸ next)

theorem grants_trace {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {c : Completion} {regs : Registers} {s : Cpu} (entry : Entry g loader owned table s) {e : Observation}
    (mem : e ∈ trace loader regs c s) : Granted g s e := by
  rw [trace_public entry, publicTrace, List.mem_append, List.mem_append] at mem
  rcases mem with (head | path) | tail
  · exact publicHead_granted entry head
  · exact publicPath_granted entry path
  · exact publicTail_granted entry tail

theorem concurrency_proof : requirements.concurrency := by
  intro g loader owned table regs c s mid t before after entry first last
  have full : Returned s.rip (continuation s) loader regs c s (before ++ after) t :=
    ⟨first.append last.1, last.2⟩
  have shape := (Returned.unique entry full (execute entry)).1
  have allows (e : Observation) (mem : e ∈ before ++ after) : Granted g s e :=
    grants_trace (regs := regs) (c := c) entry (shape ▸ mem)
  exact ⟨fun a byte peer =>
    ⟨first.commute byte peer (fun e mem => allows e (List.mem_append_left _ mem)),
      last.1.commute byte peer (fun e mem => allows e (List.mem_append_right _ mem)), last.2⟩,
    fun fd value => descriptor_prefix entry regs c shape fd value⟩

end Discv5.ShellClose.X86_64.MacOS
