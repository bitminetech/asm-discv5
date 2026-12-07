import Models.Discv5PrefixEqualX86_64

namespace Discv5.Model.PrefixEqual.X86_64

open X86

def siteAt (offset : Nat) : Option (Fin 24) :=
  (List.finRange 24).find? (fun site => offsets[site.val]! == offset)

def codeBytes (memory : Mem) (address : Val) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (memory.read (address + BitVec.ofNat 64 i)))

def siteBytes (site : Fin 24) : List UInt8 :=
  (Image.x86_64Bytes.drop offsets[site.val]!).take instructions[site.val]!.len

/-- The model memory contains every byte of every instruction at the relocated address.
The modeled memory contains values and the caller must independently establish execute access. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site : Fin 24,
    codeBytes memory (base + BitVec.ofNat 64 offsets[site.val]!) instructions[site.val]!.len =
      siteBytes site

/-- Decode the live bytes of the instruction at the current instruction pointer. -/
def fetch (base : Val) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip instructions[site.val]!.len)

def instructionAt (site : Fin 24) : Instr := instructions[site.val]!
def sitePC (base : Val) (site : Fin 24) : Val := base + BitVec.ofNat 64 offsets[site.val]!
def retire (site : Fin 24) (s : Cpu) : Cpu := step (instructionAt site) s
def executeSites (sites : List (Fin 24)) (s : Cpu) : Cpu :=
  sites.foldl (fun before site => retire site before) s

/-- Each retirement follows the real instruction pointer and decodes the live bytes
at that site before applying the pinned x86-64 instruction semantics. -/
inductive Replay (base : Val) : Cpu → List (Fin 24) → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {rest : List (Fin 24)} (site : Fin 24)
      (here : s.rip = sitePC base site) (running : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (tail : Replay base (retire site s) rest final) :
      Replay base s (site :: rest) final

def setupSites : List (Fin 24) := [0]
def roundSites : List (Fin 24) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def endGuardSites : List (Fin 24) := [1, 2, 11, 12]
def remainderSites : List (Fin 24) := [13, 14, 15, 16, 17, 18, 19]
def finishSites : List (Fin 24) := [20, 21, 22, 23]

def loopSites : Nat → Bool → List (Fin 24)
  | 0, extra => endGuardSites ++ (if extra then remainderSites else []) ++ finishSites
  | n + 1, extra => roundSites ++ loopSites n extra

/-- The sites visited by a complete call with the supplied public bit count. -/
def callSites (bits : Nat) : List (Fin 24) :=
  setupSites ++ loopSites (bits / 8) (bits % 8 != 0)

/-- Data accesses exclude instruction fetch, which is already represented by
the ordered instruction sites. RET reads one eight-byte return slot. -/
inductive DataRead where
  | inputByte (address : Val)
  | returnWord (address : Val)
  deriving DecidableEq

def dataRead (s : Cpu) (site : Fin 24) : Option DataRead :=
  let instruction := instructionAt site
  let nextRip := s.rip + BitVec.ofNat 64 instruction.len
  match instruction.op with
  | .movx .zero .d .b _ (.mem ea) =>
    some (.inputByte (ea.addr s nextRip))
  | .ret => some (.returnWord s.regs.rsp)
  | _ => none

/-- The data-read observation from the pre-instruction state, followed by
successive observations after executing the selected instructions. -/
def dataReads (s : Cpu) : List (Fin 24) → List DataRead
  | [] => []
  | site :: sites => (dataRead s site).toList ++ dataReads (retire site s) sites

def expectedReads (left right stack : Val) (count : Nat) : List DataRead :=
  (List.range count).flatMap (fun i =>
    [.inputByte (left + BitVec.ofNat 64 i), .inputByte (right + BitVec.ofNat 64 i)]) ++
      [.returnWord stack]

end Discv5.Model.PrefixEqual.X86_64
