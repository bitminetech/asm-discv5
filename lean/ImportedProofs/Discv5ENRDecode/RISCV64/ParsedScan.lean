import ImportedProofs.Discv5ENRDecode.RISCV64.Scan

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

variable {prev : Option Record} {flags : Addr}

open scoped Classical

noncomputable def parsedScript (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) :=
  let first := [Segment.parent (prefixPlan linked s input rows)]
  if acceptedPrefix input.bytes rows then first ++ scanScript linked s input rows else first

structure Scanned (linked : LinkedImage) (s u v : CPU) (input : ByteList) (rows : Array Record) : Prop where
  shape : acceptedPrefix input.bytes rows
  state : ScanState linked s input rows v
  pc : v.pc = linkedAddress linked + 842#64
  walk : PairWalk s input rows 3 0 0 none (scanMemory s input rows (savedSignature s u.mem))
    v.mem (v.reg 25#5) true
  required : ∃ record point, RequiredRecord input.bytes rows record point

theorem Parsed.scan (p : Parsed linked s input size u)
    (env : ScanHost layout ram linked start s input size placement) (here : Live layout ram start s m u)
    (call : AtZero linked s (zeroStart linked s))
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (time : peers.length = ticks (parsedScript linked s input rows)) :
    ∃ out v, ScanPath layout ram linked start s m peers (parsedScript linked s input rows) out v ∧
      peers.length ≤ 1112803 ∧ Resident linked v ∧ ExitFrame s v ∧ Frozen s v ∧
      ((reference size input.bytes = .invalidRecord ∧ v.pc = linkedAddress linked + 1004#64 ∧
        ¬(acceptedPrefix input.bytes rows ∧ ∃ record point, RequiredRecord input.bytes rows record point)) ∨
       Scanned linked s u v input rows) := by
  obtain ⟨t, first, read, frame, result⟩ := p.prefix_check parsed here.perms call
  have cost := prefix_bound linked s input rows
  rcases result with ⟨ok, pc, seq, mem⟩ | ⟨bad, pc, mem⟩
  · simp only [parsedScript, if_pos ok] at time ⊢
    obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers _ _ time
    rw [single_parent] at hl
    obtain ⟨mid, path⟩ := first.scan env.platform here hl
    have state := (p.ready call read frame mem).1
    obtain ⟨out, v, yes, last, ending, walk, dst, bound⟩ :=
      state.scan env path.live parsed ok.2.2 p.admitted.2 pc seq hr
    refine ⟨_, _, path.append last, by rw [List.length_append]; omega,
      ending.reading.image, ending.frame, ending.frozen, ?_⟩
    rw [mem] at walk
    cases yes with
    | false =>
      refine .inl ⟨walk.reject parsed p.enough, dst, ?_⟩
      intro possible
      cases (walk.iff_required parsed ok p.admitted.2).mpr possible.2
    | true => exact .inr ⟨ok, ending, dst, walk, walk.record parsed ok p.admitted.2⟩
  · simp only [parsedScript, if_neg bad] at time ⊢
    rw [single_parent] at time
    obtain ⟨out, path⟩ := first.scan env.platform here time
    refine ⟨_, _, path, by omega, read.image, frame, ?_,
      .inl ⟨Portable.badRecordPrefixReference p.enough parsed bad, pc, fun h => bad h.1⟩⟩
    rcases mem with same | stored
    · exact (p.frozen call).same same
    · exact (p.ready call read frame stored).1.frozen

end Discv5.ENRDecode.RISCV64
