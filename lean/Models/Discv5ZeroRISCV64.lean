import Models.Discv5StoreBERISCV64Replay
import Models.RISCV64RAMFrame

noncomputable section

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine granulesAt)
open Discv5.StoreBE.RISCV64 (Placement virtualMemory codeView retireDecoded pointer link outputMemory OrdinaryByteWrite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def image : List (BitVec 8) :=
  [0x91, 0xc5, 0x23, 0x00, 0x05, 0x00, 0x05, 0x05, 0xfd, 0x15, 0xdd, 0xbf, 0x82, 0x80]

def executableExtent : Nat := 16

def sites : List Site :=
  [⟨0, .compressed 0xc591, .C_BEQZ (6, c 3), .BTYPE (12, r 0, r 11, .BEQ)⟩,
   ⟨2, .base 0x00050023, .STORE (0, r 0, r 10, 1), .STORE (0, r 0, r 10, 1)⟩,
   ⟨6, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨8, .compressed 0x15fd, .C_ADDI (63, r 11), .ITYPE (4095, r 11, r 11, .ADDI)⟩,
   ⟨10, .compressed 0xbfdd, .C_J 2043, .JAL (2097142, r 0)⟩,
   ⟨12, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def siteAt (i : Fin 6) : Site := sites[i.val]'(by exact i.isLt)

def WritableRegister : Register → Bool
  | .PC | .nextPC | .x10 | .x11 => true
  | _ => false

structure Kept (before after : Machine) : Prop where
  regs : ∀ r, WritableRegister r = false → after.regs.get? r = before.regs.get? r
  tags : after.tags = before.tags
  effects : after.sailOutput = before.sailOutput
  counter : after.cycleCount = before.cycleCount
  choice : after.choiceState = before.choiceState

def count (s : Machine) : Address := (s.regs.get? .x11).getD 0
def output (s : Machine) : Region := ⟨pointer s, (count s).toNat⟩
def code (base : Address) : Region := ⟨base, executableExtent⟩

def CodeLoaded (layout : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i, i < image.length → virtualMemory layout s (base + BitVec.ofNat 64 i) = image[i]!

structure LinuxBoundary (layout : Placement) (ordinary : Address → Prop) (initial : Machine)
    (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Kept initial s → RAMFrame ordinary initial s →
    ∀ a w, (w = 2 ∨ w = 4) → a.toNat % w = 0 → Span (code base) a w →
      ReadAt (codeView layout s) s a (layout.physical a) w (.InstructionFetch ())
  storeRAM : ∀ s, Kept initial s → RAMFrame ordinary initial s →
    ∀ a, (output initial).Contains a →
    OrdinaryByteWrite s a (layout.physical a)
  execGrant : ∀ a, (code base).Contains a → layout.executable a
  writeGrant : ∀ a, (output initial).Contains a → layout.writable a
  ordinaryOutput : ∀ a, (output initial).Contains a → ordinary (layout.physical a)
  disjoint : ∀ a b, (code base).Contains a → (output initial).Contains b → layout.physical a ≠ layout.physical b
  distinct : ∀ a b, (output initial).Contains a → (output initial).Contains b →
    layout.physical a = layout.physical b → a = b

structure Entry (layout : Placement) (ordinary : Address → Prop) (base : Address) (s : Machine) : Prop where
  env : LinuxBoundary layout ordinary s base
  loaded : CodeLoaded layout s base
  codeValid : (code base).Valid
  outputValid : (output s).Valid
  noOverlap : (code base).Disjoint (output s)
  aligned : base.toNat % 4 = 0
  starts : s.regs.get? .PC = some base
  ptr : s.regs.get? .x10 = some (pointer s)
  len : s.regs.get? .x11 = some (count s)
  stack : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  returnReg : s.regs.get? .x1 = some (link s)
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : layout.executable (link s)
  returnSeparate : ¬(code base).Contains (link s)

structure Access where
  pc : Address
  granules : List (Address × Nat)
  write : Option Address

def observe (base p : Address) (site : Site) : Access :=
  let pc := base + BitVec.ofNat 64 site.offset
  ⟨pc, granulesAt pc site.encoding, match site.scalar with | .STORE _ => some p | _ => none⟩

inductive Retires (base continuation : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Retires base continuation s [] s
  | next {s after final : Machine} {tail : List Access} (site : Site)
      (inImage : site ∈ sites) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (internal : s.regs.get? .PC ≠ some continuation)
      (fetched : (fetch ()).run s = .ok (Encoding.fetchResult site.encoding) s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true after)
      (preserved : Kept s after)
      (rest : Retires base continuation after tail final) :
      Retires base continuation s (observe base (pointer s) site :: tail) final

def round (base p : Address) : List Access :=
  [observe base p (siteAt 0), observe base p (siteAt 1), observe base p (siteAt 2),
    observe base p (siteAt 3), observe base p (siteAt 4)]

def done (base : Address) : List Access := [observe base 0 (siteAt 0), observe base 0 (siteAt 5)]

def publicTrace (base p : Address) : Nat → List Access
  | 0 => done base
  | n + 1 => round base p ++ publicTrace base (p + 1) n

def fill (layout : Placement) (s : Machine) (ptr : Address) (n : Nat) : Machine :=
  outputMemory layout s ptr (List.replicate n 0)

end Discv5.Zero.RISCV64
