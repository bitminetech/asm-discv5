import Requirements.Discv5ReseedX86_64
import ImportedProofs.Discv5ReseedX86_64.Evaluate

namespace X86_64.discv5_reseed
open Discv5.Reseed.X86_64 X86 Crypto.X86_64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · refine ⟨digest_reference, ?_⟩
    intro base target branch s out authority before call sha after e d
    exact (d.audited e).serial.result.digest
  · intro base target branch s out authority before call sha after e d
    exact (d.audited e).serial.result.abi
  · intro base target branch s out authority before call sha after e d
    have actual := d.audited e
    exact ⟨actual.serial.result.frame, audited_authorized base target branch s out authority e before call sha after actual⟩
  · constructor
    · intro base target branch s authority e
      obtain ⟨out,before,call,sha,after,done,run⟩ := canonical e
      exact ⟨out,before,call,sha,after,done,run.serial.result.abi⟩
    · intro base target branch s left right lb lc ls la rb rc rs ra first second
      exact Option.some.inj (first.symm.trans second)
  · intro base target branch s out authority before call sha after e d env tick initial incoming
    exact projected_concurrent e (d.audited e) env tick initial incoming
  · intro base target branch s t l r leftAuth rightAuth lb lc ls la rb rc rs ra lEntry rEntry agree left right
    exact same_trace base target branch lEntry rEntry agree (left.audited lEntry) (right.audited rEntry)
  · intro base target branch s t l r leftAuth rightAuth lb lc ls la rb rc rs ra lEntry rEntry keys entropy left right
    exact disclosure (left.audited lEntry).serial.result.digest (right.audited rEntry).serial.result.digest keys entropy
  · intro cost base target branch s t l r leftAuth rightAuth lb lc ls la rb rc rs ra lEntry rEntry agree left right
    exact same_timing base target branch lEntry rEntry agree (left.audited lEntry) (right.audited rEntry) cost
  · intro base target branch s out authority before call sha after e d
    have ran := (d.audited e).serial
    exact ⟨ran,ran.platform⟩

end X86_64.discv5_reseed
