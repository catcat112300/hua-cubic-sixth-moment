# Compile every module of the library.
# Each file is independent (no cross-imports), so `lake env lean` per file is enough.
$ErrorActionPreference = "Continue"
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
Set-Location $PSScriptRoot
$fail = 0
Get-ChildItem "HuaCubicSixthMoment\*.lean" | ForEach-Object {
    $out = & lake env lean $_.FullName 2>&1 | Out-String
    if ($LASTEXITCODE -ne 0 -or $out -match ": error") {
        Write-Host ("FAIL  " + $_.Name)
        ($out -split "`n" | Where-Object { $_ -match "error" } | Select-Object -First 5) | Write-Host
        $script:fail = 1
    } else {
        Write-Host ("ok    " + $_.Name)
    }
}
exit $fail
